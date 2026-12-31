module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_factor
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dense
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- An isomorphism matching the pieces of two marked gluings on points
restricts to scheme isomorphisms when pairwise intersections lie at markings. -/
theorem bigJFixed_clutch_restrict {I W : Type} [Finite I] {Q R S : Scheme.{0}}
    {m k : I → ℕ} (X : ∀ i, PointedPrestableFamily S (m i))
    (Y : ∀ i, PointedPrestableFamily S (k i))
    (j : ∀ i, (X i).total ⟶ Q) (l : ∀ i, (Y i).total ⟶ R)
    [∀ i, IsClosedImmersion (j i)] [∀ i, IsClosedImmersion (l i)]
    (a b : W → I)
    (s : ∀ w, S ⟶ (X (a w)).total) (t : ∀ w, S ⟶ (X (b w)).total)
    (u : ∀ w, S ⟶ (Y (a w)).total) (v : ∀ w, S ⟶ (Y (b w)).total)
    (hi : ∀ w, s w ≫ j (a w) = t w ≫ j (b w))
    (hi' : ∀ w, u w ≫ l (a w) = v w ≫ l (b w))
    (gl : ∀ (Z : Scheme.{0}) (f : ∀ i, (X i).total ⟶ Z),
      (∀ w, s w ≫ f (a w) = t w ≫ f (b w)) → ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i)
    (gr : ∀ (Z : Scheme.{0}) (f : ∀ i, (Y i).total ⟶ Z),
      (∀ w, u w ≫ f (a w) = v w ≫ f (b w)) → ∃! F : R ⟶ Z, ∀ i, l i ≫ F = f i)
    (mx : ∀ i h, h ≠ i → ∃ p, (j i) ⁻¹' Set.range (j h) ⊆ Set.range ((X i).marking p))
    (my : ∀ i h, h ≠ i → ∃ p, (l i) ⁻¹' Set.range (l h) ⊆ Set.range ((Y i).marking p))
    (e : Q ≅ R) (he : ∀ i, Set.range (j i) = e.hom ⁻¹' Set.range (l i)) (i : I) :
    ∃ z : (X i).total ≅ (Y i).total, z.hom ≫ l i = j i ≫ e.hom := by
  obtain ⟨p,hp⟩ := bigJFixed_clutch_factor (fun i => (Y i).total) l a b u v hi' gr i
    (j i ≫ e.hom) (by
      intro h ne
      obtain ⟨o,ho⟩ := mx i h ne
      obtain ⟨U,hU,hx⟩ := qrrMarkingDense (X i) o
      refine ⟨U,hU,fun x hxu hxl => hx x hxu (ho ?_)⟩
      change j i x ∈ Set.range (j h)
      rw [he]
      exact hxl)
  obtain ⟨q,hq⟩ := bigJFixed_clutch_factor (fun i => (X i).total) j a b s t hi gl i
    (l i ≫ e.inv) (by
      intro h ne
      obtain ⟨o,ho⟩ := my i h ne
      obtain ⟨U,hU,hy⟩ := qrrMarkingDense (Y i) o
      refine ⟨U,hU,fun y hyu hyj => hy y hyu (ho ?_)⟩
      rw [he] at hyj
      change ((l i ≫ e.inv) ≫ e.hom) y ∈ Set.range (l h) at hyj
      rw [Category.assoc,e.inv_hom_id,Category.comp_id] at hyj
      exact hyj)
  refine ⟨⟨p,q,?_,?_⟩,hp⟩
  · apply (cancel_mono (j i)).mp
    rw [Category.assoc,hq,← Category.assoc,hp,Category.assoc,e.hom_inv_id,Category.comp_id,Category.id_comp]
  · apply (cancel_mono (l i)).mp
    rw [Category.assoc,hp,← Category.assoc,hq,Category.assoc,e.inv_hom_id,Category.comp_id,Category.id_comp]
end HodgeAtoms
