module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_intersections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_range_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_fibre_ranges
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.oriented_star
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- An arrow over the base carrying the output and each attaching point
to their counterparts identifies the defining ideals of all ordered pieces. -/
theorem bigJFixed_star_node_kernel {S Q R : Scheme.{0}} {n : ℕ} {m k : Fin (n+1) → ℕ}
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
    (π : Q ⟶ S) (τ : R ⟶ S)
    (hπ : ∀ i, j i ≫ π = (X i).toBase) (hτ : ∀ i, l i ≫ τ = (Y i).toBase)
    (a : Fin (m 0)) (b : Fin (k 0)) (ha : a ∉ Set.range s) (hb : b ∉ Set.range u)
    (e : Q ≅ R) (he : e.hom ≫ τ = π)
    (ho : (X 0).marking a ≫ j 0 ≫ e.hom = (Y 0).marking b ≫ l 0)
    (hn : ∀ w (z : S), ((X 0).marking (s w) ≫ j 0 ≫ e.hom) z =
      ((Y 0).marking (u w) ≫ l 0) z) (i : Fin (n+1)) :
    (l i).ker = (j i ≫ e.hom).ker := by
  let p := fun i => j i ≫ e.hom
  have cp : ∀ i, IsClosedImmersion (p i) := fun i =>
    inferInstanceAs (IsClosedImmersion (j i ≫ e.hom))
  have hp (w : Fin n) : (X 0).marking (s w) ≫ p 0 =
      (X w.succ).marking (t w) ≫ p w.succ := by
    simp only [p,← Category.assoc,hi]
  have gp (Z : Scheme.{0}) (f : ∀ i, (X i).total ⟶ Z)
      (hf : ∀ w, (X 0).marking (s w) ≫ f 0 = (X w.succ).marking (t w) ≫ f w.succ) :
      ∃! F : R ⟶ Z, ∀ i, p i ≫ F = f i := by
    obtain ⟨g,hg,uniq⟩ := gl Z f hf
    refine ⟨e.inv ≫ g,fun i => by simp [p,hg],?_⟩
    intro h hh
    have eq : e.hom ≫ h = g := uniq _ fun i => by rw [← Category.assoc]; exact hh i
    rw [← eq,e.inv_hom_id_assoc]
  have bp (i) : p i ≫ τ = (X i).toBase := by rw [show p i = j i ≫ e.hom from rfl,Category.assoc,he,hπ]
  obtain ⟨dx,cx,ox,nx,one,hit,ax,bx⟩ := bigJFixed_star_fibre_ranges X s t p τ bp a ha hp gp
  obtain ⟨dy,cy,oy,ny,_,_,ay,by'⟩ := bigJFixed_star_fibre_ranges Y u v l τ hτ b hb hj gr
  have h := bigJFixed_oriented_star τ ((Y 0).marking b ≫ l 0)
    (fun z => congrArg (fun g : S ⟶ S => g z)
      (show ((Y 0).marking b ≫ l 0) ≫ τ = 𝟙 _ by
        rw [Category.assoc,hτ,PointedPrestableFamily.marking_comp_toBase]))
    (Set.range (p 0)) (Set.range (l 0)) (fun w : Fin n => Set.range (p w.succ))
    (fun w : Fin n => Set.range (l w.succ))
    (p 0).isClosedEmbedding.isClosed_range (l 0).isClosedEmbedding.isClosed_range
    (fun w => (p w.succ).isClosedEmbedding.isClosed_range)
    (fun w => (l w.succ).isClosedEmbedding.isClosed_range) dx dy cx cy (by
      intro z
      change (X 0).marking a ≫ p 0 = _ at ho
      rw [ho] at ox
      exact ⟨⟨(ox z).1,(oy z).1⟩,(ox z).2⟩) (by
      intro w
      rw [nx,ny]
      exact congrArg Set.range (funext (hn w))) one hit ax ay bx by'
  have eq (w : Fin (n+1)) : Set.range (p w) = Set.range (l w) := by
    cases w using Fin.cases with
    | zero => exact h.1
    | succ w => exact h.2 w
  have res := bigJFixed_star_range_kernel X Y s t u v p l hp hj gp gr (Iso.refl _) eq i
  rw [Iso.refl_hom,Category.comp_id] at res
  exact res
end HodgeAtoms
