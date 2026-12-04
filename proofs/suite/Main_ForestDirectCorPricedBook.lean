import Main_ForestDirectCorLinkedRows
import Main_ForestPricedTable
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open DegreeTape

theorem priced_book_ok (method : RowMethod) {s : String} {n : ℕ} (nonempty : s ≠ "")
    (checked : pricedTable method s n=true) : verifiedJointBook method s n=true := by
  rw [priced_table_eq] at checked
  simpa only [verifiedJointBook,readJointBook,if_neg nonempty,sharedTable] using checked

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.priced_book_ok
