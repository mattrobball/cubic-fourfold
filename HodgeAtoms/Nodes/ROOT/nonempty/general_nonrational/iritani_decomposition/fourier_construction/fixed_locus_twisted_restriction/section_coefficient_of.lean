module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_paste
public section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))



/-- The node coefficient is the ordinary transported restriction of the
curve coefficient. The two target cells agree since the target is a scheme. -/
theorem bigJFixed_section_coefficient_of {S U : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hU : IsDeligneMumford U) (hS : IsDeligneMumford S) (hY : IsDeligneMumford (schemeStack Y))
    (F : StackInGroupoids.Hom U (schemeStack Y)) (k : StackInGroupoids.Hom U U)
    {G : StackInGroupoids.Hom U (schemeStack Y)} (ε : Cell(U,schemeStack Y; k.vcomp F,G))
    (z : StackInGroupoids.Hom S U) (n : Cell(S,U; z,z.vcomp k))
    {v : StackInGroupoids.Hom S (schemeStack Y)} (θ : Cell(S,schemeStack Y; z.vcomp F,v))
    (Z : D[schemeStack Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶
      (dmStackDerivedPullback F hY hU).obj Z)
    (θ' : Cell(S,schemeStack Y; z.vcomp G,v)) :
    let L := (dmDerivedPullbackCompIso F z hY hU hS).symm ≪≫ dmEtaleDerivedTwoMorphism hY hS θ
    let E := (dmDerivedPullbackCompIso G z hY hU hS).symm ≪≫ dmEtaleDerivedTwoMorphism hY hS θ'
    bigJFixed_section_coefficient hU hS hY F k ε z n θ Z χ
      (E.inv.app Z ≫ (dmStackDerivedPullback z hU hS).map χ ≫ L.hom.app Z) := by
  intro L E
  apply (bigJFixed_section_coefficient_iff ..).mpr
  intro l x s
  let C := (dmDerivedPullbackCompIso F k hY hU hU).symm ≪≫ dmEtaleDerivedTwoMorphism hY hU ε
  have hp : L.hom.app Z = s.hom.app _ ≫ (dmStackDerivedPullback z hU hS).map (C.hom.app Z) ≫
      E.hom.app Z := bigJFixed_node_paste hU hS hY F k ε z n θ Z θ'
  have hx : x = C.hom.app Z ≫ χ :=
    (Category.assoc ((dmDerivedPullbackCompIso F k hY hU hU).inv.app Z)
      ((dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z) χ).symm
  rw [hx]
  change L.hom.app Z ≫ _ = s.hom.app _ ≫
    (dmStackDerivedPullback z hU hS).map (C.hom.app Z ≫ χ) ≫ L.hom.app Z
  rw [hp]
  simp only [CategoryTheory.Functor.map_comp,Category.assoc,Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
