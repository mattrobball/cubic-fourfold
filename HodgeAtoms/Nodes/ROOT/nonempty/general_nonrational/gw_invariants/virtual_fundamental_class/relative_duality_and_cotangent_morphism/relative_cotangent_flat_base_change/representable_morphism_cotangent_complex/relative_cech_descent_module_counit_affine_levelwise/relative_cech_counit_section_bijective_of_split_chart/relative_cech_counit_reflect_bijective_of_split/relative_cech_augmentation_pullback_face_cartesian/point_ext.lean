module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}

/-- Evaluating the adjoint of a module map at a point is applying the map to the pulled back
section at that point. -/
theorem evaluateDirectImageSection_homEquiv (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) (Q : SheafOfModules.{u + 1} (ringCatSheaf S))
    (α : (modulePullback R S φ).obj N ⟶ Q) {V : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (m : N.val.obj (op V)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q)
        φ.geometric p
        ((((modulePullbackDirectImageAdjunction R S φ).homEquiv N Q α).val.app (op V)).hom m) =
      (α.val.app (op U)).hom (modulePullbackPointValue φ N p m) := by
  refine Eq.trans ?_ (modulePullbackPointValue_app φ N Q α p m).symm
  exact congrArg _ (modulePullbackMateOnTypes_homEquiv_section φ N Q α V m).symm

/-- A module map out of a module pullback is determined by its adjoint mate on sections. -/
theorem modulePullback_hom_ext_of_mate (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) (Q : SheafOfModules.{u + 1} (ringCatSheaf S))
    (α β : (modulePullback R S φ).obj N ⟶ Q)
    (h : ∀ (V : Cᵒᵖ) (m : N.val.obj V),
      (modulePullbackMateOnTypes φ N Q α).hom.app V m =
        (modulePullbackMateOnTypes φ N Q β).hom.app V m) : α = β := by
  have hm : modulePullbackMateOnTypes φ N Q α = modulePullbackMateOnTypes φ N Q β :=
    Sheaf.hom_ext (NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ (h V)))
  apply ((modulePullbackDirectImageAdjunction R S φ).homEquiv N Q).injective
  apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})).map_injective
  apply (cancel_mono ((eqToIso (moduleDirectImage_comp_underlying φ)).hom.app Q)).1
  exact (modulePullbackMateOnTypes_apply φ N Q α).symm.trans
    (hm.trans (modulePullbackMateOnTypes_apply φ N Q β))

/-- Two module maps out of a module pullback agree when they agree on all pulled back sections
at all points. -/
theorem modulePullback_hom_ext (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R)) (Q : SheafOfModules.{u + 1} (ringCatSheaf S))
    (α β : (modulePullback R S φ).obj N ⟶ Q)
    (h : ∀ (V : C) (U : D) (p : (φ.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (m : N.val.obj (op V)),
      (α.val.app (op U)).hom (modulePullbackPointValue φ N p m) =
        (β.val.app (op U)).hom (modulePullbackPointValue φ N p m)) : α = β := by
  refine modulePullback_hom_ext_of_mate φ N Q α β fun V m => ?_
  exact evaluateDirectImageSection_ext φ.geometric fun U p =>
    (modulePullbackPointValue_app φ N Q α p m).symm.trans
      ((h V.unop U p m).trans (modulePullbackPointValue_app φ N Q β p m))

/-- Two module maps out of an iterated module pullback agree when they agree on all sections
pulled back twice at points. -/
theorem modulePullback_modulePullback_hom_ext (f : RingedToposMorphism R S)
    (g : RingedToposMorphism S T) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf T))
    (α β : (modulePullback S T g).obj ((modulePullback R S f).obj M) ⟶ Q)
    (h : ∀ (V : C) (W : D) (X : B)
        (s : (f.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
        (q : (g.geometric.L.obj
          ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op X))
        (m : M.val.obj (op V)),
      (α.val.app (op X)).hom (modulePullbackPointValue g ((modulePullback R S f).obj M) q
          (modulePullbackPointValue f M s m)) =
        (β.val.app (op X)).hom (modulePullbackPointValue g ((modulePullback R S f).obj M) q
          (modulePullbackPointValue f M s m))) : α = β := by
  apply ((modulePullbackDirectImageAdjunction S T g).homEquiv _ Q).injective
  refine modulePullback_hom_ext f M _ _ _ fun V W s m => ?_
  exact evaluateDirectImageSection_ext g.geometric
    (F := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose H (forget AddCommGrpCat.{u + 1})).obj Q) fun X q =>
    (evaluateDirectImageSection_homEquiv g _ Q α q _).trans
      ((h V W X s q m).trans (evaluateDirectImageSection_homEquiv g _ Q β q _).symm)

/-- Pulled back sections at points are natural in the module. -/
theorem modulePullbackPointValue_naturality (φ : RingedToposMorphism R S)
    {N N' : SheafOfModules.{u + 1} (ringCatSheaf R)} (a : N ⟶ N') {V : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (m : N.val.obj (op V)) :
    (((modulePullback R S φ).map a).val.app (op U)).hom (modulePullbackPointValue φ N p m) =
      modulePullbackPointValue φ N' p ((a.val.app (op V)).hom m) := by
  have e := (modulePullbackDirectImageAdjunction R S φ).homEquiv_naturality_left a
    (𝟙 ((modulePullback R S φ).obj N'))
  rw [Category.comp_id] at e
  have h : ((((modulePullbackDirectImageAdjunction R S φ).homEquiv N _
          ((modulePullback R S φ).map a)).val.app (op V)).hom m) =
      ((((modulePullbackDirectImageAdjunction R S φ).homEquiv N' _
          (𝟙 ((modulePullback R S φ).obj N'))).val.app (op V)).hom ((a.val.app (op V)).hom m)) := by
    rw [e, SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  refine (evaluateDirectImageSection_homEquiv φ N _ ((modulePullback R S φ).map a) p m).symm.trans
    ?_
  refine (congrArg (fun z => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((modulePullback R S φ).obj N'))
    φ.geometric p z) h).trans ?_
  exact evaluateDirectImageSection_homEquiv φ N' _ (𝟙 ((modulePullback R S φ).obj N')) p
    ((a.val.app (op V)).hom m)

end HodgeAtoms.Stack
