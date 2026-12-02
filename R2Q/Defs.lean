import Mathlib

/-!
# Definitions for the Boolean degree-2 paper

The $q$-ary cube, Boolean functions on it, the three degrees of difference,
the interaction graph of a Boolean function of degree at most two, and the
number of relevant variables.
-/

namespace R2Q

open Finset

/-- A point of the `q`-ary cube of dimension `n`. -/
abbrev Pt (q n : ℕ) := Fin n → ZMod q

variable {q n : ℕ}

/-- `f` is Boolean: it takes only the values `0` and `1`. -/
def IsBool (f : Pt q n → ℂ) : Prop := ∀ x, f x = 0 ∨ f x = 1

/-- `x` with coordinate `i` set to `a`. -/
def setC (x : Pt q n) (i : Fin n) (a : ZMod q) : Pt q n := Function.update x i a

/-- First difference in coordinate `i`, between the values `a` and `b`. -/
def d1 (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (x : Pt q n) : ℂ :=
  f (setC x i a) - f (setC x i b)

/-- Second mixed difference in coordinates `i`, `j`, on the rectangle `a,b × c,d`. -/
def d2 (f : Pt q n → ℂ) (i j : Fin n) (a b c d : ZMod q) (x : Pt q n) : ℂ :=
  f (setC (setC x i a) j c) - f (setC (setC x i a) j d)
    - f (setC (setC x i b) j c) + f (setC (setC x i b) j d)

/-- Third mixed difference on a cube `a,b × c,d × e,g`. -/
def d3 (f : Pt q n → ℂ) (i j k : Fin n) (a b c d e g : ZMod q) (x : Pt q n) : ℂ :=
  d2 f i j a b c d (setC x k e) - d2 f i j a b c d (setC x k g)

/-- `f` has degree at most `2`: every third mixed difference vanishes.
This is the second reading of the paper (a finite sum of functions of at most
two coordinates), stated in the difference form the proof uses. -/
def DegLE2 (f : Pt q n → ℂ) : Prop :=
  ∀ (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
    ∀ (a b c d e g : ZMod q) (x : Pt q n), d3 f i j k a b c d e g x = 0

/-- `i` is a relevant variable of `f`: changing it alone can change the value. -/
def Relevant (f : Pt q n → ℂ) (i : Fin n) : Prop :=
  ∃ (a b : ZMod q) (x : Pt q n), f (setC x i a) ≠ f (setC x i b)

/-- `ij` is an edge of the interaction graph: the mixed difference does not vanish. -/
def Adj (f : Pt q n → ℂ) (i j : Fin n) : Prop :=
  ∃ (a b c d : ZMod q) (x : Pt q n), d2 f i j a b c d x ≠ 0

end R2Q
