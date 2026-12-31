module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chart_section_spec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.model
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.differential_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


set_option quotPrecheck false
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

/-- The chart model of an étale morphism computes its action on all sections. -/
theorem traceKernel_model_section_cast {U : Scheme.{u}}
    {B C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (b : B ⟶ C) (V : U.Opens) (x : (schemeEtaleZariskiModulePresheaf U B).obj (op V)) :
    cast (etaleZariskiDirectImage_obj_eq_top U C V) (((Zar U).map b).val.app (small V) x) =
      (b.val.app (op (OpenAt U V))).hom (cast (etaleZariskiDirectImage_obj_eq_top U B V) x) := by
  have h := etaleZariskiDirectImage_map_app_cast U b (small V)
    (cast (etaleZariskiDirectImage_obj_eq_top U B V) x)
  rw [cast_cast, cast_eq] at h
  exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq h).trans (cast_heq _ _)))

/-- The section map of an invertible model, followed by passage to the
corresponding étale open, is injective. -/
theorem traceKernel_chart_section_inj {U : Scheme.{u}} (L : U.Modules)
    (C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj L.val ≅ schemeEtaleZariskiModulePresheaf U C)
    (V : U.Opens) :
    Function.Injective (fun x : Γ(L,V) => cast (etaleZariskiDirectImage_obj_eq_top U C V)
      (t.hom.app (op V) (ULift.up x))) := by
  intro x y h
  have he := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  have ht := congrArg (t.inv.app (op V)) (eq_of_heq he)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← PresheafOfModules.comp_app, t.hom_inv_id] at ht
  exact congrArg ULift.down ht

attribute [local irreducible] etaleZariskiRingedToposMorphism
private theorem traceKernel_mate_intro_aux {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (cP : (etaleTopology (schemeStack P).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (cU : (etaleTopology (schemeStack U).toSchPseudofunctor).HasSheafCompose
      (forget₂ CommRingCat RingCat.{u+1}))
    (wU : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u+1})
    (bU : (etaleTopology (schemeStack U).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u+1})
    {F : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)) ⥤
      SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (adj : F ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (hF : F = @Sheaf.modulePullback _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))))
    (hadj : HEq adj (@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ cP cU wU bU _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))))
    (m : F.obj A ⟶ B)
    (m₀ : (Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap i)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))).obj A ⟶ B)
    (hm₀ : HEq m₀ m)
    (h : ∀ (W : P.Opens) (s : N.val.obj (op W)),
    rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app (op W) s)) =
      chartMateSection i (P := A) (Q := B) (adj.homEquiv A B m) W
        (rP.hom.app (op W) (ULift.up s))) : isChartModulePullbackMap i N A B rP rU m₀ := by
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
  exact isChartModulePullbackMap_of_spec i N A B rP rU
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    cP cU wU bU adj hF hadj
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism P))
    (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (Sheaf.moduleDirectImage_comp_underlying g)
    (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta HEq.rfl
    m m₀ hm₀ fun W s => (h W s).trans
    (chartMateSection_comparison i A B W (rP.hom.app (op W) (ULift.up s)) (adj.homEquiv A B m)).symm

/-- A sectionwise formula for the mate suffices for the pullback model condition. -/
theorem traceKernel_chart_of_mate {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U C) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    ∀ (d : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ C),
    (∀ (W : P.Opens) (x : Γ(N,W)),
      s.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W x)) =
        chartMateSection i ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A C d)
          W (r.hom.app (op W) (ULift.up x))) →
    isChartModulePullbackMap i N A C r s d := by
  intro g d h
  refine traceKernel_mate_intro_aux i N A C r s inferInstance inferInstance inferInstance inferInstance
    (Sheaf.modulePullbackDirectImageAdjunction _ _ g)
    (pullback_eq i _ _ _ _ _ _ _ _ _ _ _ _)
    (adj_heq i _ _ _ _ _ _ _ _ _ _ _ _) d d HEq.rfl ?_
  intro W x
  have hx := h W x
  rw [Scheme.Hom.pullbackSections_apply] at hx
  exact hx

/-- A commuting triangle of pullback models acts on all sections by the model change. -/
theorem traceKernel_chart_model_map {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U C)
    (b : B ⟶ C) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    ∀ (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B)
      (d : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ C),
    isChartModulePullbackMap i N A B r s m → m ≫ b = d →
    isChartModulePullbackMap i N A C r t d →
    ∀ (V : U.Opens) (y : Γ((Scheme.Modules.pullback i).obj N,V)),
      ((Zar U).map b).val.app (small V) (s.hom.app (op V) (ULift.up y)) =
        t.hom.app (op V) (ULift.up y) := by
  intro g m d hm hd hd' V y
  have h := chartModulePullbackMap_map i (𝟙 N) (𝟙 A) b r r s t
    (by intro W x; rw [CategoryTheory.Functor.map_id]; rfl) m d hm hd'
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hd.symm) V y
  rw [CategoryTheory.Functor.map_id] at h
  exact h

/-- A section equation in the Zariski model transfers to the corresponding étale open. -/
theorem traceKernel_section_cast_of_map {U : Scheme.{u}}
    {B C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (b : B ⟶ C) (V : U.Opens) (x : (schemeEtaleZariskiModulePresheaf U B).obj (op V))
    (y : (schemeEtaleZariskiModulePresheaf U C).obj (op V))
    (h : ((Zar U).map b).val.app (small V) x = y) :
    cast (etaleZariskiDirectImage_obj_eq_top U C V) y =
      (b.val.app (op (OpenAt U V))).hom (cast (etaleZariskiDirectImage_obj_eq_top U B V) x) := by
  subst y
  exact traceKernel_model_section_cast b V x

/-- Transport a Zariski model along a module isomorphism with its action on sections. -/
theorem traceKernel_model_comp {U : Scheme.{u}} {M L : U.Modules}
    {C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))}
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj L.val ≅ schemeEtaleZariskiModulePresheaf U C)
    (f : M ⟶ L) [IsIso f] :
    ∃ e : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj M.val ≅ schemeEtaleZariskiModulePresheaf U C,
      ∀ (V : U.Opens) (y : Γ(M,V)),
        e.hom.app (op V) (ULift.up y) = t.hom.app (op V) (ULift.up (f.app V y)) := by
  obtain ⟨e,he⟩ := exists_uliftModulePresheafIso (asIso f)
  refine ⟨e ≪≫ t, fun V y => ?_⟩
  rw [Iso.trans_hom, PresheafOfModules.comp_app, ConcreteCategory.comp_apply, he]
  rfl

/-- If a mate agrees with a scheme map on pulled sections over all opens,
the étale map agrees with that scheme map in the pullback model. -/
theorem traceKernel_mate_transport {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U C)
    (b : B ⟶ C) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    ∀ (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B)
      (d : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ C),
    isChartModulePullbackMap i N A B r s m → m ≫ b = d →
    (∀ (W : P.Opens) (x : Γ(N,W)),
      t.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections N W x)) =
        chartMateSection i ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A C d)
          W (r.hom.app (op W) (ULift.up x))) →
    ∀ (V : U.Opens) (y : Γ((Scheme.Modules.pullback i).obj N,V)),
      cast (etaleZariskiDirectImage_obj_eq_top U C V)
        (t.hom.app (op V) (ULift.up y)) =
      (b.val.app (op (OpenAt U V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U B V) (s.hom.app (op V) (ULift.up y))) := by
  refine fun m d hm hd hf V y =>
    traceKernel_section_cast_of_map b V (s.hom.app (op V) (ULift.up y))
      (t.hom.app (op V) (ULift.up y))
      (traceKernel_chart_model_map i N A B C r s t b m d hm hd
        (traceKernel_chart_of_mate i N A C r t d hf) V y)

end HodgeAtoms.Stack
