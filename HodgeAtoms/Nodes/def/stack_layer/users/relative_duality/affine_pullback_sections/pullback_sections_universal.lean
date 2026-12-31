module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

/-!
# The universal property of the sections of a pulled back module

If modules on both sides are determined by their sections over chosen objects `W` and `U`, and
sections of direct images over `W` are sections over `U`, then the sections over `U` of the
pullback of `N` are the scalar extension of the sections of `N` over `W`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- If linear maps on sections over `W` lift to maps of sheaves `N ⟶ T`, and `ev` identifies the
sections of `T` over `W` with a module semilinearly, every semilinear map out of the sections of
`N` is induced by a map of sheaves. -/
private theorem exists_map_of_semilinear (N T : SheafOfModules.{u + 1} (ringCatSheaf R)) {W : C}
    (hN : Function.Surjective
      (fun t : N ⟶ T => (SheafOfModules.evaluation (ringCatSheaf R) (op W)).map t))
    {B P : Type*} [Ring B] [AddCommGroup P] [Module B P]
    (c : (ringCatSheaf R).obj.obj (op W) → B) (ev : T.val.obj (op W) → P)
    (hev : Function.Bijective ev) (hadd : ∀ x y, ev (x + y) = ev x + ev y)
    (hsmul : ∀ (b : (ringCatSheaf R).obj.obj (op W)) (x : T.val.obj (op W)),
      ev (b • x) = c b • ev x)
    (g : N.val.obj (op W) → P) (gadd : ∀ x y, g (x + y) = g x + g y)
    (gsmul : ∀ (b : (ringCatSheaf R).obj.obj (op W)) (x : N.val.obj (op W)),
      g (b • x) = c b • g x) :
    ∃ t : N ⟶ T, ∀ m, ev ((t.val.app (op W)).hom m) = g m := by
  let e := Equiv.ofBijective ev hev
  have he : ∀ y, ev (e.symm y) = y := e.apply_symm_apply
  let G : N.val.obj (op W) →ₗ[(ringCatSheaf R).obj.obj (op W)] T.val.obj (op W) :=
    { toFun := fun m => e.symm (g m)
      map_add' := fun x y => hev.1 (by rw [he, hadd, he, he, gadd])
      map_smul' := fun b x => hev.1
        ((he _).trans ((gsmul b x).trans ((hsmul b _).trans (congrArg (c b • ·) (he _))).symm)) }
  obtain ⟨t, ht⟩ := hN (ModuleCat.ofHom G)
  exact ⟨t, fun m => (congrArg ev (ConcreteCategory.congr_hom ht m)).trans (he _)⟩

/-- Semilinear maps out of the sections of `N` extend uniquely to linear maps out of the sections
of the pullback of `N`. -/
@[blueprint "module_pullback_sections_universal"]
theorem modulePullbackPointValue_existsUnique (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (hev : ∀ F : Sheaf K (Type (u + 1)),
      Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric p))
    (hN : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf R), Function.Bijective
      (fun t : N ⟶ M => (SheafOfModules.evaluation (ringCatSheaf R) (op W)).map t))
    (hP : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf S), Function.Surjective
      (fun t : (modulePullback R S φ).obj N ⟶ M =>
        (SheafOfModules.evaluation (ringCatSheaf S) (op U)).map t))
    (hQ : ∀ Q : ModuleCat.{u + 1} ((ringCatSheaf S).obj.obj (op U)),
      ∃ M : SheafOfModules.{u + 1} (ringCatSheaf S),
        Nonempty ((SheafOfModules.evaluation (ringCatSheaf S) (op U)).obj M ≅ Q))
    (Q : ModuleCat.{u + 1} ((ringCatSheaf S).obj.obj (op U)))
    (g : N.val.obj (op W) → Q) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (b : (ringCatSheaf R).obj.obj (op W)) (x : N.val.obj (op W)), g (b • x) =
      (show (ringCatSheaf S).obj.obj (op U) from
        cotangentPulledBackRingSections φ.geometric φ.structureMap p b) • g x) :
    ∃! g' : ((modulePullback R S φ).obj N).val.obj (op U) ⟶ Q,
      ∀ m : N.val.obj (op W), g'.hom (modulePullbackPointValue φ N p m) = g m := by
  obtain ⟨M, ⟨e₀⟩⟩ := hQ Q
  let e : M.val.obj (op U) ≅ Q := e₀
  let T : SheafOfModules.{u + 1} (ringCatSheaf R) := (moduleDirectImage φ).obj M
  let ev : T.val.obj (op W) → M.val.obj (op U) := fun x =>
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M) φ.geometric p x
  have hbij : Function.Bijective ev := hev _
  have hlin := evaluateDirectImageSection_linear φ M p
  let ei : Q → M.val.obj (op U) := fun q => e.inv.hom q
  have eiadd : ∀ x y, ei (x + y) = ei x + ei y := fun x y => map_add e.inv.hom x y
  have eismul : ∀ (b : (ringCatSheaf S).obj.obj (op U)) (x : Q), ei (b • x) = b • ei x :=
    fun b x => map_smul e.inv.hom b x
  have heei : ∀ q, e.hom.hom (ei q) = q := fun q => ConcreteCategory.congr_hom e.inv_hom_id q
  have heie : ∀ q, ei (e.hom.hom q) = q := fun q => ConcreteCategory.congr_hom e.hom_inv_id q
  obtain ⟨t, ht⟩ := exists_map_of_semilinear N ((moduleDirectImage φ).obj M) (hN _).2
    (B := (ringCatSheaf S).obj.obj (op U)) (P := M.val.obj (op U))
    (cotangentPulledBackRingSections φ.geometric φ.structureMap p) ev hbij hlin.1 hlin.2
    (fun m => ei (g m)) (fun x y => (congrArg ei (hadd x y)).trans (eiadd _ _))
    (fun b x => (congrArg ei (hsmul b x)).trans (eismul _ _))
  let adj := modulePullbackDirectImageAdjunction R S φ
  have key : ∀ (a : (modulePullback R S φ).obj N ⟶ M) (m : N.val.obj (op W)),
      (a.val.app (op U)).hom (modulePullbackPointValue φ N p m) =
        ev (((adj.homEquiv N M a).val.app (op W)).hom m) := fun a m =>
    (modulePullbackPointValue_app φ N M a p m).trans
      (congrArg ev (modulePullbackMateOnTypes_homEquiv_section φ N M a W m))
  let a := (adj.homEquiv N M).symm t
  have ha : adj.homEquiv N M a = t := (adj.homEquiv N M).apply_symm_apply t
  have hx : ∀ m : N.val.obj (op W),
      (a.val.app (op U)).hom (modulePullbackPointValue φ N p m) = ei (g m) := fun m =>
    (key a m).trans ((congrArg ev (congrArg (fun r : N ⟶ T =>
      (r.val.app (op W)).hom m) ha)).trans (ht m))
  refine ⟨a.val.app (op U) ≫ e.hom, fun m => ?_, fun g'' hg'' => ?_⟩
  · exact (congrArg e.hom.hom (hx m)).trans (heei (g m))
  · obtain ⟨b, hb⟩ := hP M (g'' ≫ e.inv)
    have hb' : b.val.app (op U) = g'' ≫ e.inv := hb
    have hba : b = a := by
      refine (adj.homEquiv N M).injective ((hN T).1 ?_)
      ext m
      refine hbij.1 ?_
      refine (key b m).symm.trans (Eq.trans ?_ (key a m))
      refine Eq.trans ?_ (hx m).symm
      refine (congrArg (fun r : ((modulePullback R S φ).obj N).val.obj (op U) ⟶ M.val.obj (op U) =>
        r.hom (modulePullbackPointValue φ N p m)) hb').trans ?_
      exact congrArg ei (hg'' m)
    have h3 : g'' = b.val.app (op U) ≫ e.hom :=
      ((Iso.comp_inv_eq e).mp hb'.symm)
    exact h3.trans (by rw [hba])

end HodgeAtoms.Stack
