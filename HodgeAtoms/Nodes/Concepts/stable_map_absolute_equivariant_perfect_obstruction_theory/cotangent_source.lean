module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

universe u

set_option cleanup.letToHave false
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {U M : StackOver S}
variable {π : StackInGroupoids.Hom U.X M.X}
variable {actU : DmStackGroupAction (G := G) U.X U.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}
variable (m : EquivariantDmStackMorphism U.X M.X U.toBase M.toBase π actU actM)

variable (hU : IsDeligneMumford U.X) (hM : IsDeligneMumford M.X)
variable (hGU : IsDeligneMumford (groupSchemeActionProduct G U).X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
variable (sq : DmActionCartesianSquares m)
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "prU" => (groupSchemeActionProjectionPseudofunctor G U : StackInGroupoids.Hom (groupSchemeActionProduct G U).X U.X)
local notation "prM" => (groupSchemeActionProjectionPseudofunctor G M : StackInGroupoids.Hom (groupSchemeActionProduct G M).X M.X)




/-- A base-change compatible arrow is equivariant for the direct image
descent if the two faces agree along the marked image comparison. -/
theorem directImageDescent_of_faces
    (hZ : IsDeligneMumford (tripDom (G := G) U.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (N : DerivedCategory.{1} (DifferentialStackModules U.X))
    (K : DerivedCategory.{1} (DifferentialStackModules M.X))
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj N ⟶ K)
    (dL : EquivariantActionGroupoidDescent S G hM actM K
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (hbc : ∀ {T V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M.X)
      (k : StackInGroupoids.Hom V U.X) (π' : StackInGroupoids.Hom V T)
      (v : @TwoCartesianSquareAt _ _ _ _ _ V.toSchPseudofunctor π g k π')
      (hT : IsDeligneMumford T) (hV : IsDeligneMumford V),
      hasAffineNodalSchemeCharts π' ∧ IsIso (nodalCartesianDerivedComparison v hU hM hV hT N)) :
      let J₀ := @dmStackDerivedPullback U.X (groupSchemeActionProduct G ⟨U.X,U.toBase⟩).X (groupSchemeActionProjectionPseudofunctor G ⟨U.X,U.toBase⟩) hU hGU (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
      let J₁ := dmStackDerivedPullback actU.smul hU hGU
      let T₀ := @dmStackDerivedPullback M.X (groupSchemeActionProduct G ⟨M.X,M.toBase⟩).X (groupSchemeActionProjectionPseudofunctor G ⟨M.X,M.toBase⟩) hM hGM (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
      let T₁ := dmStackDerivedPullback actM.smul hM hGM
      let W := (unboundedTotalDirectImage E[π,hM,hU]).obj N
      ∀ (D : EquivariantActionGroupoidDescent S G hU actU N hGU
          (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _)),
        let δ : J₀.obj N ≅ J₁.obj N := D.descentIso
        let ε : T₀.obj K ≅ T₁.obj K := dL.descentIso
        IsDmSmallQcoh hM W →
        (∀ z : T₀.obj W ≅ T₁.obj W,
          z.hom ≫ nodalCartesianDerivedComparison sq.action hU hM hGU hGM N =
            nodalCartesianDerivedComparison sq.projection hU hM hGU hGM N ≫
              (unboundedTotalDirectImage E[m.onProduct,hGM,hGU]).map
                δ.hom →
          T₀.map φ ≫ ε.hom = z.hom ≫ T₁.map φ) →
        ∃ dE : EquivariantActionGroupoidDescent S G hM actM W hGM
          (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
          IsEquivariantDerivedHom hM actM dE dL φ := by
  intro J₀ J₁ T₀ T₁ W D δ ε hq heq
  have b₀ := (hbc prM prU m.onProduct sq.projection hGM hGU).2
  have b₁ := (hbc actM.smul actU.smul m.onProduct sq.action hGM hGU).2
  obtain ⟨dE, he⟩ := exists_directImageDescent (C := U) (M := M) m hU hM hGU hGM sq N hZ hW D
    dL.faceDropAction (fun r V => by
      have hb := (hbc _ _ r V hW hZ).2
      exact IsIso.mono_of_iso _) hq
  refine ⟨dE, ?_⟩
  rw [isEquivariantDerivedHom_iff, he]
  let z := dmActionDirectImageMarker (C := U) (M := M) m hU hM hGU hGM sq N D.descentIso
  exact heq z.val z.property

end HodgeAtoms
