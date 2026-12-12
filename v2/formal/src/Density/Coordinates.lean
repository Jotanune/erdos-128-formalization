import Density.Shelf
import Density.Squares

/-! Initial vertices in their given order. In each wing write the consecutive
root masks first, then the edges within that wing in lexicographic order. -/
namespace L128.Density
open L128.Balance.Gram (Booklet)

@[noinline] def digit (e : Bool) (k : ℕ) : ℕ := if e then 1 <<< k else 0

def front0 (v : View) : ℕ :=
  digit (v 0 1) 0 + digit (v 0 2) 1 + digit (v 0 3) 2 + digit (v 1 2) 3 +
  digit (v 1 3) 4 + digit (v 2 3) 5

def back0 (v : View) : ℕ :=
  digit (v 4 5) 0 + digit (v 4 6) 1 + digit (v 4 7) 2 + digit (v 5 6) 3 +
  digit (v 5 7) 4 + digit (v 6 7) 5

def square0 (d : Booklet) (v : View) : ℤ :=
  d.word 0 (front0 v) (back0 v)

def key2 (v : View) : ℕ :=
  digit (v 0 1) 0

def front2 (v : View) : ℕ :=
  digit (v 0 2) 0 + digit (v 1 2) 1 + digit (v 0 3) 2 + digit (v 1 3) 3 +
  digit (v 0 4) 4 + digit (v 1 4) 5 + digit (v 2 3) 6 + digit (v 2 4) 7 +
  digit (v 3 4) 8

def back2 (v : View) : ℕ :=
  digit (v 0 5) 0 + digit (v 1 5) 1 + digit (v 0 6) 2 + digit (v 1 6) 3 +
  digit (v 0 7) 4 + digit (v 1 7) 5 + digit (v 5 6) 6 + digit (v 5 7) 7 +
  digit (v 6 7) 8

def square2 (d : Booklet) (v : View) : ℤ :=
  d.word (key2 v) (front2 v) (back2 v)

def key4 (v : View) : ℕ :=
  digit (v 0 1) 0 + digit (v 0 2) 1 + digit (v 0 3) 2 + digit (v 1 2) 3 +
  digit (v 1 3) 4 + digit (v 2 3) 5

def front4 (v : View) : ℕ :=
  digit (v 0 4) 0 + digit (v 1 4) 1 + digit (v 2 4) 2 + digit (v 3 4) 3 +
  digit (v 0 5) 4 + digit (v 1 5) 5 + digit (v 2 5) 6 + digit (v 3 5) 7 +
  digit (v 4 5) 8

def back4 (v : View) : ℕ :=
  digit (v 0 6) 0 + digit (v 1 6) 1 + digit (v 2 6) 2 + digit (v 3 6) 3 +
  digit (v 0 7) 4 + digit (v 1 7) 5 + digit (v 2 7) 6 + digit (v 3 7) 7 +
  digit (v 6 7) 8

def square4 (d : Booklet) (v : View) : ℤ :=
  d.word (key4 v) (front4 v) (back4 v)

def key6 (v : View) : ℕ :=
  digit (v 0 1) 0 + digit (v 0 2) 1 + digit (v 0 3) 2 + digit (v 0 4) 3 +
  digit (v 0 5) 4 + digit (v 1 2) 5 + digit (v 1 3) 6 + digit (v 1 4) 7 +
  digit (v 1 5) 8 + digit (v 2 3) 9 + digit (v 2 4) 10 + digit (v 2 5) 11 +
  digit (v 3 4) 12 + digit (v 3 5) 13 + digit (v 4 5) 14

def front6 (v : View) : ℕ :=
  digit (v 0 6) 0 + digit (v 1 6) 1 + digit (v 2 6) 2 + digit (v 3 6) 3 +
  digit (v 4 6) 4 + digit (v 5 6) 5

def back6 (v : View) : ℕ :=
  digit (v 0 7) 0 + digit (v 1 7) 1 + digit (v 2 7) 2 + digit (v 3 7) 3 +
  digit (v 4 7) 4 + digit (v 5 7) 5

def square6 (d : Booklet) (v : View) : ℤ :=
  d.word (key6 v) (front6 v) (back6 v)

def signature4 (v : View) (j : Rank) : ℕ :=
  digit (v 0 j) 0 + digit (v 1 j) 1 + digit (v 2 j) 2 + digit (v 3 j) 3

def head4 (v : View) : Tile := ⟨v 4 5,signature4 v 4,signature4 v 5⟩
def tail4 (v : View) : Tile := ⟨false,signature4 v 6,signature4 v 7⟩
def charge4 (d : Shelf) (v : View) : ℤ :=
  d.pay false (key4 v) (head4 v) (tail4 v)

def signature6 (v : View) (j : Rank) : ℕ :=
  digit (v 0 j) 0 + digit (v 1 j) 1 + digit (v 2 j) 2 + digit (v 3 j) 3 +
  digit (v 4 j) 4 + digit (v 5 j) 5

def head6 (v : View) : Tile := ⟨v 6 7,signature6 v 6,signature6 v 7⟩
def charge6 (d : Shelf) (v : View) : ℤ :=
  d.pay true (key6 v) (head6 v) Tile.empty

variable {V Ω : Type*}

theorem seen (B : Reader V Ω) (x : Draw V Ω) (i j : Rank) (h : i ≤ j) :
    view B x i j=B ((x j).2 i) (x i).1 (x j).1 := by
  simp only [view,min_eq_left h,max_eq_right h]
theorem at0 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 0=a := rfl
theorem at1 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 1=b := rfl
theorem at2 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 2=c := rfl
theorem at3 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 3=d := rfl
theorem at4 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 4=e := rfl
theorem at5 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 5=f := rfl
theorem at6 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 6=g := rfl
theorem at7 (a b c d e f g h : Site V Ω) :
    eight a b c d e f g h 7=h := rfl

def flag0 (B : Reader V Ω) (a b c d : Site V Ω) : ℕ :=
  digit (B (b.2 0) a.1 b.1) 0 + digit (B (c.2 0) a.1 c.1) 1 + digit (B (d.2 0) a.1 d.1) 2 + digit (B (c.2 1) b.1 c.1) 3 +
  digit (B (d.2 1) b.1 d.1) 4 + digit (B (d.2 2) c.1 d.1) 5

def flag2 (B : Reader V Ω) (a b c d e : Site V Ω) : ℕ :=
  digit (B (c.2 0) a.1 c.1) 0 + digit (B (c.2 1) b.1 c.1) 1 + digit (B (d.2 0) a.1 d.1) 2 + digit (B (d.2 1) b.1 d.1) 3 +
  digit (B (e.2 0) a.1 e.1) 4 + digit (B (e.2 1) b.1 e.1) 5 + digit (B (d.2 2) c.1 d.1) 6 + digit (B (e.2 2) c.1 e.1) 7 +
  digit (B (e.2 3) d.1 e.1) 8

def code2 (B : Reader V Ω) (a b : Site V Ω) : ℕ :=
  digit (B (b.2 0) a.1 b.1) 0

def flag4 (B : Reader V Ω) (a b c d e f : Site V Ω) : ℕ :=
  digit (B (e.2 0) a.1 e.1) 0 + digit (B (e.2 1) b.1 e.1) 1 + digit (B (e.2 2) c.1 e.1) 2 + digit (B (e.2 3) d.1 e.1) 3 +
  digit (B (f.2 0) a.1 f.1) 4 + digit (B (f.2 1) b.1 f.1) 5 + digit (B (f.2 2) c.1 f.1) 6 + digit (B (f.2 3) d.1 f.1) 7 +
  digit (B (f.2 4) e.1 f.1) 8

def code4 (B : Reader V Ω) (a b c d : Site V Ω) : ℕ :=
  digit (B (b.2 0) a.1 b.1) 0 + digit (B (c.2 0) a.1 c.1) 1 + digit (B (d.2 0) a.1 d.1) 2 + digit (B (c.2 1) b.1 c.1) 3 +
  digit (B (d.2 1) b.1 d.1) 4 + digit (B (d.2 2) c.1 d.1) 5

def mark4 (B : Reader V Ω) (a b c d : Site V Ω) : Mark V Ω where
  tag x := digit (B (x.2 0) a.1 x.1) 0 + digit (B (x.2 1) b.1 x.1) 1 + digit (B (x.2 2) c.1 x.1) 2 + digit (B (x.2 3) d.1 x.1) 3
  port := 4
  fresh := by intros; rfl

def flag6 (B : Reader V Ω) (a b c d e f g : Site V Ω) : ℕ :=
  digit (B (g.2 0) a.1 g.1) 0 + digit (B (g.2 1) b.1 g.1) 1 + digit (B (g.2 2) c.1 g.1) 2 + digit (B (g.2 3) d.1 g.1) 3 +
  digit (B (g.2 4) e.1 g.1) 4 + digit (B (g.2 5) f.1 g.1) 5

def code6 (B : Reader V Ω) (a b c d e f : Site V Ω) : ℕ :=
  digit (B (b.2 0) a.1 b.1) 0 + digit (B (c.2 0) a.1 c.1) 1 + digit (B (d.2 0) a.1 d.1) 2 + digit (B (e.2 0) a.1 e.1) 3 +
  digit (B (f.2 0) a.1 f.1) 4 + digit (B (c.2 1) b.1 c.1) 5 + digit (B (d.2 1) b.1 d.1) 6 + digit (B (e.2 1) b.1 e.1) 7 +
  digit (B (f.2 1) b.1 f.1) 8 + digit (B (d.2 2) c.1 d.1) 9 + digit (B (e.2 2) c.1 e.1) 10 + digit (B (f.2 2) c.1 f.1) 11 +
  digit (B (e.2 3) d.1 e.1) 12 + digit (B (f.2 3) d.1 f.1) 13 + digit (B (f.2 4) e.1 f.1) 14

def mark6 (B : Reader V Ω) (a b c d e f : Site V Ω) : Mark V Ω where
  tag x := digit (B (x.2 0) a.1 x.1) 0 + digit (B (x.2 1) b.1 x.1) 1 + digit (B (x.2 2) c.1 x.1) 2 + digit (B (x.2 3) d.1 x.1) 3 +
            digit (B (x.2 4) e.1 x.1) 4 + digit (B (x.2 5) f.1 x.1) 5
  port := 6
  fresh := by intros; rfl

end L128.Density
