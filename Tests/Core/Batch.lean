import GWBasic.Core.Batch

open GWBasic.Core

-- A file is raw numbered text submitted to the scanner in edit order.
#guard (Batch.read "20 ?2\r\n10 ?1\r20\n\t\x1aBAD").toOption ==
  some (["20 ?2", "10 ?1", "20"].map (·.toUTF8.data.toList))
#guard !(Batch.read "10 END\nRUN").isOk
#guard !(Batch.read "10 ?\"é\"").isOk
#guard (Batch.read ("10 REM " ++ String.ofList (List.replicate 248 'x'))).isOk
#guard !(Batch.read ("10 REM " ++ String.ofList (List.replicate 249 'x'))).isOk
