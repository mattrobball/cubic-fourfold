module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ring_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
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

set_option backward.isDefEq.respectTransparency false in
/-- The chosen transfer is the scalar extension comparison followed by
the map of differentials of the canonical lift, already simplicially. -/
theorem ringMap_simplicial_factor (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    let S := presheafCotangentAugmentedStages a.hom ⋙ Over.map f
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ F) ⋙ Sh
    let G := moduleDirectImage g
    ∀ (comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ (a ≫ b))
      (j : S ⟶ T) (κ : P ⟶ Q ⋙ G),
      (∀ m, (j.app m).left = ((resolution A.obj).map f).left.app m) →
      (∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
        (κ.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator a n V x) =
          (η.app (augmentedModule (S.obj (op (SimplexCategory.mk n))))).app (op V)
            (generator (S.obj (op (SimplexCategory.mk n))) (op V) x)) →
      (ringedToposCotangentSimplicialMap_exists a (a ≫ b) g d comm).choose =
        κ ≫ Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight j F) Sh) G := by
  intro g d f S T F Sh η P Q G comm j κ hj hk
  let Y := cotangentSimplicialModuleOfSheafMap (a ≫ b)
  let w : Q ⟶ Y := Functor.whiskerRight (Functor.whiskerRight j F) Sh
  let k := (ringedToposCotangentSimplicialMap_exists a (a ≫ b) g d comm).choose
  apply NatTrans.ext
  funext Δ
  obtain ⟨⟨n⟩⟩ := Δ
  let i := op (SimplexCategory.mk n)
  obtain ⟨c, hc⟩ := cotangentVariableDifferentials a n (G.obj (Y.obj i))
  apply c.injective
  apply NatTrans.ext
  funext U
  obtain ⟨V⟩ := U
  apply ConcreteCategory.hom_ext
  intro y
  let x := MvPolynomial.X (R := A.obj.obj (op V)) y
  let z := cotangentSheafGenerator a n V x
  refine (hc (k.app i) V y).trans ?_
  refine Eq.trans ?_ (hc (κ.app i ≫ G.map (w.app i)) V y).symm
  refine (ringMap_transfer_generator a b comm n V x).trans ?_
  symm
  let t := (κ.app i).val.app (op V) z
  refine (moduleDirectImage_map_app g (w.app i) (op V) t).trans ?_
  have ht : t = (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) :=
    hk n V x
  refine (congrArg ((w.app i).val.app (op V)) ht).trans ?_
  let v := F.map (j.app i)
  let u := generator (S.obj i) (op V) x
  refine (congrArg (fun p => p.app (op V) u) (η.naturality v).symm).trans ?_
  refine (congrArg ((η.app (augmentedModule (T.obj i))).app (op V))
    (augmentedModuleMap_generator (j.app i) (op V) x)).trans ?_
  rw [cotangentSheafGenerator_eq]
  exact congrArg (fun m : (S.obj i).left ⟶ (T.obj i).left => (η.app (augmentedModule (T.obj i))).app (op V)
    (generator (T.obj i) (op V) (m.right.app (op V) x))) (hj i)
end HodgeAtoms.Stack
