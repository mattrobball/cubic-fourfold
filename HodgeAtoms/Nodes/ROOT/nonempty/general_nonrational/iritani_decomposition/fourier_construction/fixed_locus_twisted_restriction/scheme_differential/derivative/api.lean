module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.section
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)
open CategoryTheory.Sheaf TopologicalSpace
local notation "ηg" g:arg => inducedEtaleRingedToposMorphism g
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _))
local notation "Zg" g:arg => zariskiLiftedRingedToposMorphism.{0,1} g
local notation "under" R:arg => (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose _ (forget AddCommGrpCat.{1}))

/-- Evaluation detects the compatibility of a module map with a map of
underlying sheaves on a ringed site. -/
theorem bigJFixed_direct_derivative {C : Type 1} [SmallCategory C] {K : GrothendieckTopology C}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {T : Sheaf K CommRingCat.{1}} (η : RingedToposMorphism T T)
    (N : SheafOfModules.{1} (ringCatSheaf T)) (m : N ⟶ (moduleDirectImage η).obj N)
    (d : (sheafCompose _ (forget CommRingCat.{1})).obj T ⟶ (under T).obj N)
    (hd : ∀ (V U : C) (a : (η.geometric.L.obj
        ((presheafToSheaf K (Type 1)).obj (yoneda.obj V))).obj.obj (op U))
        (x : T.obj.obj (op V)),
        evaluateDirectImageSection (F := (under T).obj N) η.geometric a
          (m.val.app (op V) (d.hom.app (op V) x)) =
        d.hom.app (op U) (cotangentPulledBackRingSections η.geometric η.structureMap a x)) :
      d ≫ (under T).map m ≫
        (eqToIso (moduleDirectImage_comp_underlying η)).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _
          η.structureMap) ≫ η.geometric.R.map d := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  apply evaluateDirectImageSection_ext η.geometric (F := (under T).obj N)
  intro U a
  refine (hd V.unop U a x).trans ?_
  have hm := evaluateDirectImageSection_map η.geometric d a
    (((RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _
      η.structureMap).hom.app V x)
  refine Eq.trans ?_ hm.symm
  exact congrArg (d.hom.app (op U)) (evaluateDirectImageSection_ring η.geometric η.structureMap a x).symm

/-- The section formula for the stack differential gives a commuting square
of underlying sheaves of types. -/
theorem bigJFixed_etale_derivative {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom X X) (p : StackInGroupoids.Hom X Y) :
    let φ := inducedEtaleRingedToposMorphism p hY hX
    let η := inducedEtaleRingedToposMorphism g hX hX
    let N := (sheafDifferentialPair φ.structureMap).1
    let W := under (structureSheafCommRing X.toSchPseudofunctor)
    let d : (sheafCompose _ (forget CommRingCat.{1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ W.obj N :=
      ⟨{ app := fun _ => TypeCat.ofHom (fun z => (sheafDifferentialPair φ.structureMap).2.d z)
         naturality := fun _ _ f => by
           ext z
           exact (sheafDifferentialPair φ.structureMap).2.d_map f z }⟩
    ∀ D : (dmModulePullback g hX hX).obj N ⟶ N,
      DmRelativeDifferentialOnSections hY hX hY hX p
        p g D →
      d ≫ W.map ((dmModulePullbackAdj g hX hX).homEquiv _ _ D) ≫
        (eqToIso (moduleDirectImage_comp_underlying η)).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _
          η.structureMap) ≫ η.geometric.R.map d := by
  refine fun D hD => ?_
  exact bigJFixed_direct_derivative (inducedEtaleRingedToposMorphism g hX hX) _
    ((dmModulePullbackAdj g hX hX).homEquiv _ _ D) _
    ((dmRelativeDifferentialOnSections_iff hY hX hY hX p p g D).mp hD)

end HodgeAtoms
