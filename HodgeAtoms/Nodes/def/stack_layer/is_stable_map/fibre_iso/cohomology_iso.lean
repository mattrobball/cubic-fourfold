module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-!
# Cohomology of the structure sheaf is invariant under isomorphisms over a base ring
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For an isomorphism `φ : Z ≅ Z'` of schemes over `Spec R`, the cohomology groups
`Hⁿ(Z, 𝒪_Z)` and `Hⁿ(Z', 𝒪_Z')` are isomorphic as `R`-modules. -/
@[blueprint "def.stack_layer.is_stable_map.fibre_iso.cohomology_iso"]
theorem nonempty_cohomology_trivial_linearEquiv_of_iso (R : Type u) [CommRing R]
    {Z Z' : Scheme.{u}} [Z.Over (Spec (.of R))] [Z'.Over (Spec (.of R))] (φ : Z ≅ Z')
    [φ.hom.IsOver (Spec (.of R))] (n : ℕ) :
    Nonempty (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Z).obj n ≃ₗ[R]
      Scheme.Modules.Cohomology (InvertibleSheaf.trivial Z').obj n) := by
  have : φ.inv.IsOver (Spec (.of R)) := ⟨by
    rw [← CategoryTheory.HomIsOver.comp_over (f := φ.hom) (S := Spec (.of R)),
      φ.inv_hom_id_assoc]⟩
  -- Pushforward along `φ.inv` and along `φ.hom` are inverse equivalences, so pushforward along
  -- `φ.inv` is the left adjoint of pushforward along `φ.hom`, that is, pullback along `φ.hom`.
  let E : Z'.Modules ≌ Z.Modules := CategoryTheory.Equivalence.mk
    (Scheme.Modules.pushforward φ.inv) (Scheme.Modules.pushforward φ.hom)
    ((Scheme.Modules.pushforwardId Z').symm ≪≫
      Scheme.Modules.pushforwardCongr (by simp) ≪≫
      (Scheme.Modules.pushforwardComp φ.inv φ.hom).symm)
    (Scheme.Modules.pushforwardComp φ.hom φ.inv ≪≫
      Scheme.Modules.pushforwardCongr (by simp) ≪≫ Scheme.Modules.pushforwardId Z)
  let a : Scheme.Modules.pullback φ.hom ≅ Scheme.Modules.pushforward φ.inv :=
    (Scheme.Modules.pullbackPushforwardAdjunction φ.hom).leftAdjointUniq E.toAdjunction
  let i : (InvertibleSheaf.trivial Z).obj ≅
      (Scheme.Modules.pushforward φ.inv).obj (InvertibleSheaf.trivial Z').obj :=
    InvertibleSheaf.trivialObjIsoUnit Z ≪≫ (Scheme.Modules.pullbackObjUnitIso φ.hom).symm ≪≫
      a.app _ ≪≫ (Scheme.Modules.pushforward φ.inv).mapIso
        (InvertibleSheaf.trivialObjIsoUnit Z').symm
  exact ⟨(Scheme.Modules.cohomologyBaseLinearEquivOfIso R i n).trans
    (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv φ.inv R _ n)⟩

end HodgeAtoms
