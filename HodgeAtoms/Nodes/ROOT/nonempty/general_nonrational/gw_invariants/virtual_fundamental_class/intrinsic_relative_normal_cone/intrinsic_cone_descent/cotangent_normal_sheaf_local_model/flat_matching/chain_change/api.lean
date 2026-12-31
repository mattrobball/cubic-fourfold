module
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.underlying_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.alternating_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}
open PresheafCotangent PresheafPolynomial
open HomologicalComplex AlgebraicTopology

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of an invertible simplicial transfer extends to cochains
with the same degreewise adjoint and strict postcomposition. -/
theorem exists_alternatingAdjointIso
    {U V : Type*} [Category* U] [Category* V] [Preadditive U] [Preadditive V]
    [Limits.HasZeroObject U] [Limits.HasZeroObject V]
    {L : U ⥤ V} {G : V ⥤ U} (adj : L ⊣ G) [L.Additive]
    {P : SimplicialObject U} {Q : SimplicialObject V}
    (κ : P ⟶ Q ⋙ G) [IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ)] :
    let K := (alternatingFaceMapComplex _).obj P
    let W := (alternatingFaceMapComplex _).obj Q
    let p := ComplexShape.embeddingDownNat
    let h : p.f 0 = 0 := rfl
    let n := op (SimplexCategory.mk 0)
    let E := alternatingFaceMapComplexCompMapHomologicalComplexIso L
    ∃ i : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend p) ≅ W.extend p,
      (K.extendXIso p h).inv ≫ adj.homEquiv _ _ (i.hom.f 0) =
        κ.app n ≫ G.map (W.extendXIso p h).inv ∧
      ∀ {Z : SimplicialObject V} (w : Q ⟶ Z) (k : P ⟶ Z ⋙ G),
        k = κ ≫ Functor.whiskerRight w G →
        (mapExtendCanonicalIso L K p).hom ≫ (p.extendFunctor _).map
          ((E.app P).hom ≫ (alternatingFaceMapComplex _).map
            (((adj.whiskerRight _).homEquiv P Z).symm k)) =
        i.hom ≫ (p.extendFunctor _).map ((alternatingFaceMapComplex _).map w) := by
  intro K W p h n E
  let l := ((adj.whiskerRight _).homEquiv P Q).symm κ
  obtain ⟨i, h0, hp⟩ := exists_alternatingChangeIso L l
  refine ⟨i, ?_, ?_⟩
  · rw [← adj.homEquiv_naturality_left]
    have hh : L.map (K.extendXIso p h).inv ≫ i.hom.f 0 =
        l.app n ≫ (W.extendXIso p h).inv := h0 0
    rw [hh, adj.homEquiv_naturality_right]
    have hl : l.app n = (adj.homEquiv (P.obj n) (Q.obj n)).symm (κ.app n) :=
      Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app adj κ n
    rw [hl]
    exact congrArg (fun q => q ≫ G.map (W.extendXIso p h).inv)
      ((adj.homEquiv (P.obj n) (Q.obj n)).apply_symm_apply (κ.app n))
  · intro Z w k hk
    rw [hk]
    erw [(adj.whiskerRight _).homEquiv_naturality_right_symm κ w]
    exact hp w

set_option backward.isDefEq.respectTransparency false in
/-- Strict factorization of the fixed-site cotangent chain map through
the resolution with changed augmentation, with the degree-zero adjoint. -/
theorem exists_ringMapCochainIso (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    let S := presheafCotangentAugmentedStages a.hom ⋙ Over.map f
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ F) ⋙ Sh
    let L := modulePullback B C g
    letI : L.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let adj := modulePullbackDirectImageAdjunction B C g
    let K := (alternatingFaceMapComplex _).obj P
    let W := (alternatingFaceMapComplex _).obj Q
    let p := ComplexShape.embeddingDownNat
    let h : p.f 0 = 0 := rfl
    let n := op (SimplexCategory.mk 0)
    ∀ j : S ⟶ T, (∀ m, (j.app m).left = ((resolution A.obj).map f).left.app m) →
      ∃ i : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentCochainComplexOfSheafMap a) ≅ (towerCochainFunctor C).obj (S ⋙ F),
        ringedCotangentCompositionChainMap a b =
          i.hom ≫ (towerCochainFunctor C).map (Functor.whiskerRight j F) ∧
        ∀ (V : D) (x : (S.obj n).left.right.obj (op V)),
          ((adj.homEquiv _ _ (i.hom.f 0)).val.app (op V))
            ((K.extendXIso p h).inv.val.app (op V) (cotangentSheafGenerator a 0 V x)) =
          (W.extendXIso p h).inv.val.app (op V)
            ((η.app (augmentedModule (S.obj n))).app (op V) (generator (S.obj n) (op V) x)) := by
  intro g f S T F Sh η P Q L
  let : L.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro adj K W p h n j hj
  let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
  have comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ (a ≫ b) := by
    dsimp only [g, ringedToposMorphismOfRingMap, d]
    rw [← Category.assoc, (RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality a,
      Category.assoc]
    rfl
  obtain ⟨κ, hi, hk, hv⟩ := exists_ringMapTransferIso a b adj comm j hj
  let w := Functor.whiskerRight (Functor.whiskerRight j F) Sh
  obtain ⟨i, ee, hp⟩ := exists_alternatingAdjointIso adj κ
  refine ⟨i, ?_, ?_⟩
  · exact hp w _ hk
  · intro V x
    let z := cotangentSheafGenerator a 0 V x
    refine (congrArg (fun q => q.val.app (op V) z) ee).trans ?_
    refine (moduleDirectImage_map_app g (W.extendXIso p h).inv (op V)
      ((κ.app n).val.app (op V) z)).trans ?_
    exact congrArg ((W.extendXIso p h).inv.val.app (op V)) (hv 0 V x)
end HodgeAtoms.Stack
