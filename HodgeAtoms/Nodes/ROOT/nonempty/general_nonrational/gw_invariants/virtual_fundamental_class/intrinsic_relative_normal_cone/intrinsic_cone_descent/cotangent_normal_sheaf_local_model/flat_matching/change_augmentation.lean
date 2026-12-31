module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.scalar_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.variable_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff.api
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of the simplicial differential module is the change
of augmentation of the same polynomial resolution, with the canonical
formula on all differential generators. -/
theorem exists_ringMapSimplicialIso (a : A ⟶ B) (b : B ⟶ C)
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    {G : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)}
    (adj : F ⊣ G) :
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ augmentedDifferentials (a.hom ≫ b.hom)) ⋙ Sh
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map b ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
    ∀ (e : G ⋙ flatB ≅ flatC),
      (∀ M, ∃ m : G.obj M ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
        ∀ V (x : (G.obj M).val.obj V), (m.val.app V).hom x = (e.hom.app M).hom.app V x) →
    ∃ κ : P ⟶ Q ⋙ G, IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ) ∧
      ∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
        let i := op (SimplexCategory.mk n)
        (e.hom.app (Q.obj i)).hom.app (op V)
          ((κ.app i).val.app (op V) (cotangentSheafGenerator a n V x)) =
        (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) := by
  intro flatB flatC S Sh η P Q ψ e hm
  obtain ⟨j, hj⟩ := ringMap_restrictScalarsIso b G e hm
  let X := presheafCotangentAugmentedStages a.hom
  obtain ⟨w, hw⟩ := augmentedDifferentials_changeAugmentation a.hom b.hom X S
    (fun _ => 𝟙 _) (fun θ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ => Category.id_comp _) (fun _ => Category.comp_id _)
  obtain ⟨v, hv⟩ := sheafifyRestrictScalarsMap
    ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map b)
    (X ⋙ augmentedDifferentials a.hom) (S ⋙ augmentedDifferentials (a.hom ≫ b.hom)) w
  let κ : P ⟶ Q ⋙ G := v ≫ Functor.whiskerLeft Q j.inv
  refine ⟨κ, ?_⟩
  suffices h : ∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let i := op (SimplexCategory.mk n)
      (e.hom.app (Q.obj i)).hom.app (op V)
        ((κ.app i).val.app (op V) (cotangentSheafGenerator a n V x)) =
      (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) from
    ⟨ringMapVariableAdjoint a b adj e κ h, h⟩
  intro n V x i
  let z := cotangentSheafGenerator a n V x
  have h : κ.app i ≫ j.hom.app (Q.obj i) = v.app i := by
    change (v.app i ≫ j.inv.app _) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  refine (hj (Q.obj i) (op V) ((κ.app i).val.app (op V) z)).symm.trans ?_
  refine (congrArg (fun p => p.val.app (op V) z) h).trans ?_
  dsimp only [z]
  rw [cotangentSheafGenerator_eq]
  refine (hv i (op V) (generator (X.obj i) (op V) x)).trans ?_
  exact congrArg ((η.app (augmentedModule (S.obj i))).app (op V)) (hw i (op V) x)
end HodgeAtoms.Stack
