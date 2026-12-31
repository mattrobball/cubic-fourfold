module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Staging

universe u

/-! ## Chart-local comparisons for the Knudsen staging lemma

Bookkeeping for the chart argument of the Knudsen staging lemma. Let `π : G ⟶ S` be a
projective-line bundle over `S`, `k : T ⟶ S` a base change, and `f : T ⟶ G` a closed Cartier
section of `G_T = G ×_S T` with `f ≫ π = k`. Let `X ⟶ T` be a `T`-scheme.

* `pullback_comp_iso`: pullback along the pullback of a morphism splits as pullback along the
  composite;
* `iSup_pullback_affineOpens_eq_top`: the pullbacks of the affine charts of `G` along a
  morphism `f : X ⟶ G` range over a cover of `X`;
* `isIso_of_chart_pullbacks`: a morphism of modules on `X` that is an isomorphism after pullback
  to the preimage of every affine chart of `G` is an isomorphism. -/

section Pullback

/-- Pullback along the pullback of a morphism splits as pullback along the composite. -/
noncomputable def pullback_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) : ((Scheme.Modules.pullback (f ≫ g)).obj M) ≅
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) :=
  ((Scheme.Modules.pullbackComp f g).app M).symm

end Pullback

section Glue

/-- The pullbacks of the affine charts of `G` along `f : X ⟶ G` range over a cover of `X`. -/
lemma iSup_pullback_affineOpens_eq_top {X G : Scheme.{u}} (f : X ⟶ G) :
    ⨆ U : G.affineOpens, f ⁻¹ᵁ (U : G.Opens) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]

/-- A morphism of modules on `X` is an isomorphism if its pullbacks to the preimages of the
affine charts of `G` are isomorphisms. -/
theorem isIso_of_chart_pullbacks {X G : Scheme.{u}} (f : X ⟶ G) {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ U : G.affineOpens,
      IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : G.Opens)).ι).map φ)) : IsIso φ := by
  exact (Scheme.Modules.isIso_iff_of_isOpenCover
    (U := fun U : G.affineOpens => f ⁻¹ᵁ (U : G.Opens))
    (iSup_pullback_affineOpens_eq_top f) φ).2 h

end Glue

end HodgeAtoms.Staging
