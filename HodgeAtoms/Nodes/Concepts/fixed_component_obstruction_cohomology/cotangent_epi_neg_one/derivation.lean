module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.tower_epi
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.derivation.api
import StacksFrontier.CategoryTheory.Sites.Modules.FreeAlgebraConormalDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsEtaleLocalization

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite
open Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `η` be a morphism of ringed topoi with locally surjective structure map
`h : η⁻¹B ⟶ B'`, and let `t : A' ⟶ η⁻¹B` be the inverse image of `φ : A ⟶ B` up to an isomorphism
of the bases. If a derivation of `B` over `A` into the direct image of the conormal sheaf of `h`
sends every section, pulled back into the kernel of `h`, to its conormal class, then
`L_{η⁻¹B/A'} ⊗ B' ⟶ L_{B'/A'}` is an epimorphism in degree `-1`. -/
theorem towerCotangentBaseChange_epi_of_directImage_derivation
    {C D : Type u} [SmallCategory C] [SmallCategory D] [HasBinaryProducts C]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} {A' B' : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory (targetModules.{u, u, u} K B')]
    (φ : A ⟶ B) (η : RingedToposMorphism B B')
    [Presheaf.IsLocallySurjective K η.structureMap.hom]
    (a : (ringedInverseImage η.geometric).obj A ⟶ A') [IsIso a]
    (t : A' ⟶ (ringedInverseImage η.geometric).obj B)
    (ht : (ringedInverseImage η.geometric).map φ = a ≫ t)
    (E : PresheafOfModulesOfCommRing.Derivation'
      ((moduleDirectImage η).obj (Stacks.Sites.Conormal.conormalSheaf.{u, u, u, u} K
        ((ringedInverseImage η.geometric).obj B) B' η.structureMap)).val φ.hom)
    (hE : ∀ (V : C) (U : D)
      (p : (η.geometric.L.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj V))).obj.obj (op U))
      (z : B.obj.obj (op V))
      (hz : cotangentPulledBackRingSections η.geometric (𝟙 _) p z ∈
        kernelIdeal η.structureMap.hom (op U)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{u})).obj
            (Stacks.Sites.Conormal.conormalSheaf.{u, u, u, u} K
              ((ringedInverseImage η.geometric).obj B) B' η.structureMap))
          η.geometric p (E.d z) =
        conormalClass.{u, u, u, u} K ((ringedInverseImage η.geometric).obj B)
          ((ringedInverseImage η.geometric).obj B) B' (𝟙 _) η.structureMap (op U) ⟨_, hz⟩) :
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (towerCotangentBaseChange.{u, u, u} K t η.structureMap))) := by
  obtain ⟨Der, hDer⟩ := exists_derivation_restrictScalars_of_derivation_directImage η
    (Stacks.Sites.Conormal.conormalSheaf.{u, u, u, u} K
      ((ringedInverseImage η.geometric).obj B) B' η.structureMap) φ E
  have hbase : (inv a).hom ≫ ((ringedInverseImage η.geometric).map φ).hom = t.hom := by
    have h : inv a ≫ (ringedInverseImage η.geometric).map φ = t := by
      rw [ht, IsIso.inv_hom_id_assoc]
    exact congrArg (fun k => k.hom) h
  refine towerCotangentBaseChange_epi_of_derivation t η.structureMap
    (Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase (inv a).hom hbase Der) fun U x => ?_
  apply eq_of_forall_pullback_data η (Stacks.Sites.Conormal.conormalSheaf.{u, u, u, u} K
    ((ringedInverseImage η.geometric).obj B) B' η.structureMap) x.val
  intro U' f V p z hz
  have hz' : cotangentPulledBackRingSections η.geometric (𝟙 _) p z ∈
      kernelIdeal η.structureMap.hom (op U') := by
    rw [hz]
    exact map_kernel η.structureMap.hom f.op x.property
  refine (Der.d_map f.op x.val).symm.trans ?_
  refine (congrArg (fun y => Der.d (X := op U') y) hz.symm).trans ?_
  refine (hDer p z).trans ((hE V U' p z hz').trans ?_)
  refine Eq.trans ?_ (conormalClass_map_restriction.{u, u, u, u} K
    ((ringedInverseImage η.geometric).obj B) ((ringedInverseImage η.geometric).obj B) B' (𝟙 _)
    η.structureMap f.op x)
  exact congrArg (conormalClass.{u, u, u, u} K _ _ B' (𝟙 _) η.structureMap (op U'))
    (Subtype.ext hz)

end HodgeAtoms.Stack
