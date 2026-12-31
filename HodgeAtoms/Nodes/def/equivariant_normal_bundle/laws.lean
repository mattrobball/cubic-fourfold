module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.normal_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism `Ψ : a^* N ≅ q^* N` of the normal bundle equal to the equivariant one is the
isomorphism of a coherent linearization. -/
private theorem exists_normalLinearization_of_eq {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Hom.conormal i.left).obj)) :
    let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩
    ∀ (hCoh : SheafOfModules.IsCoherent N.obj) (Ψ : (Scheme.Modules.pullback ((Over.forget S).map
        (ModObj.smul (M := G) (X := Over.mk pZ)))).obj N.obj ≅
      (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pZ)))).obj N.obj),
      Ψ = (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
          (equivariantNormalPullbackIso (G := G) i hC) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N) →
      ∃ L : CoherentLinearizationGeneral (G := G) pZ N.obj, L.pullbackIso = Ψ := by
  intro N hCoh Ψ hΨ
  refine ⟨⟨Ψ, hCoh, ?_, ?_⟩, rfl⟩
  · intro a q u hua huq
    have k := equivariantNormalPullbackIso_unit_of_heq (G := G) i hC _ rfl
      (X := Z) (X' := (Over.forget S).obj (G ⊗ Over.mk pZ)) rfl rfl
      (a := a) (q := q) HEq.rfl HEq.rfl N.obj HEq.rfl Ψ (heq_of_eq hΨ) (u := u) HEq.rfl hua huq
    with_reducible exact k
  · intro a q m b r hma hbq hmq
    have k := equivariantNormalPullbackIso_cocycle_of_heq (G := G) i hC _ rfl
      (X := (Over.forget S).obj (Over.mk pZ)) (X' := (Over.forget S).obj (G ⊗ Over.mk pZ)) rfl rfl
      (a := a) (q := q) HEq.rfl HEq.rfl N.obj HEq.rfl Ψ (heq_of_eq hΨ)
      (X'' := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pZ)) rfl (m := m) (b := b) (r := r)
      HEq.rfl HEq.rfl HEq.rfl hma hbq hmq
    with_reducible exact k

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `a^* N ≅ q^* N` of the normal bundle of an equivariant closed immersion into a
scheme with an action of a flat group scheme satisfies the unit and cocycle laws, and the normal
bundle is coherent on a locally Noetherian scheme: it is a coherent linearization. -/
@[blueprint "equivariant_normal_linearization_laws"]
theorem equivariantNormalLinearization_laws {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Hom.conormal i.left).obj)) :
    let N := FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩
    ∃ L : CoherentLinearizationGeneral (G := G) pZ N.obj,
      L.pullbackIso =
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
          (equivariantNormalPullbackIso (G := G) i hC) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ N) := by
  intro N
  have hCoh : SheafOfModules.IsCoherent N.obj :=
    haveI : IsLocallyNoetherian Z := inferInstance
    haveI : Scheme.Modules.isFiniteLocallyFree Z N.obj := N.property
    HodgeAtoms.qc_finite_type_is_coherent_module (X := Z) N.obj
  exact exists_normalLinearization_of_eq (G := G) i hC hCoh _ rfl

end HodgeAtoms
