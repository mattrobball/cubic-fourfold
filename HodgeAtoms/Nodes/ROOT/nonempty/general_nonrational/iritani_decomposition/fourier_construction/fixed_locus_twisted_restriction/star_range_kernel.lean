module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_intersections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_restrict
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Preservation of the ordered pieces on points implies the ideal-sheaf
criterion for ordered arrows, also for nonreduced test schemes. -/
theorem bigJFixed_star_range_kernel {S Q R : Scheme.{0}} {n : ℕ} {m k : Fin (n+1) → ℕ}
    (X : ∀ i, PointedPrestableFamily S (m i)) (Y : ∀ i, PointedPrestableFamily S (k i))
    (s : Fin n ↪ Fin (m 0)) (t : ∀ w : Fin n, Fin (m w.succ))
    (u : Fin n ↪ Fin (k 0)) (v : ∀ w : Fin n, Fin (k w.succ))
    (j : ∀ i, (X i).total ⟶ Q) (l : ∀ i, (Y i).total ⟶ R)
    [∀ i, IsClosedImmersion (j i)] [∀ i, IsClosedImmersion (l i)]
    (hi : ∀ w, (X 0).marking (s w) ≫ j 0 = (X w.succ).marking (t w) ≫ j w.succ)
    (hj : ∀ w, (Y 0).marking (u w) ≫ l 0 = (Y w.succ).marking (v w) ≫ l w.succ)
    (gl : ∀ (Z : Scheme.{0}) (f : ∀ i, (X i).total ⟶ Z),
      (∀ w, (X 0).marking (s w) ≫ f 0 = (X w.succ).marking (t w) ≫ f w.succ) →
        ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i)
    (gr : ∀ (Z : Scheme.{0}) (f : ∀ i, (Y i).total ⟶ Z),
      (∀ w, (Y 0).marking (u w) ≫ f 0 = (Y w.succ).marking (v w) ≫ f w.succ) →
        ∃! F : R ⟶ Z, ∀ i, l i ≫ F = f i)
    (e : Q ≅ R) (he : ∀ i, Set.range (j i) = e.hom ⁻¹' Set.range (l i)) (i : Fin (n+1)) :
    (l i).ker = (j i ≫ e.hom).ker := by
  obtain ⟨z,hz⟩ := bigJFixed_clutch_restrict X Y j l (fun _ => 0) Fin.succ
    (fun w => (X 0).marking (s w)) (fun w => (X w.succ).marking (t w))
    (fun w => (Y 0).marking (u w)) (fun w => (Y w.succ).marking (v w)) hi hj gl gr
    (bigJFixed_star_intersections X s t j hi gl).1
    (bigJFixed_star_intersections Y u v l hj gr).1 e he i
  rw [← hz,Scheme.Hom.ker_comp_of_isIso]
end HodgeAtoms
