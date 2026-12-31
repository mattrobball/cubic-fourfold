module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Evaluating the unit of a module pull-back along a ringed geometric morphism
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

local notation3 (prettyPrint := false) "aW " W:max =>
  CategoryTheory.Functor.obj (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.obj yoneda W)
local notation3 (prettyPrint := false) "aM " k:max =>
  CategoryTheory.Functor.map (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.map yoneda k)

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
  (g : Sheaf.RingedToposMorphism B B')
  {M : SheafOfModules.{w} (ringCatSheaf B)}
  (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
  (adj : P ⊣ Sheaf.moduleDirectImage g)

/-- The value at a point of the image of `y` under the unit of an adjunction whose right adjoint
is the module direct image: the pull-back of the section `y` to the point `p`. -/
def moduleUnitEvaluation {V : C} {U : D} (p : (g.geometric.L.obj (aW V)).obj.obj (op U))
    (y : M.val.obj (op V)) : (P.obj M).val.obj (op U) :=
  evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) g.geometric p
    ((adj.unit.app M).val.app (op _) y)

/-- Restricting the pull-back of a section restricts the point. -/
theorem moduleUnitEvaluation_restrict {V : C} {U U' : D} (h : U' ⟶ U)
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (y : M.val.obj (op V)) :
    (P.obj M).val.map h.op (moduleUnitEvaluation g P adj p y) =
      moduleUnitEvaluation g P adj ((g.geometric.L.obj (aW V)).obj.map h.op p) y :=
  (evaluateDirectImageSection_point_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) h p
    ((adj.unit.app M).val.app (op V) y)).symm

/-- A morphism out of a module pull-back evaluates on the pull-back of a section by evaluating
its transpose. -/
theorem moduleUnitEvaluation_hom {V : C} {U : D} {M' : SheafOfModules.{w} (ringCatSheaf B')}
    (θ : P.obj M ⟶ M') (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (y : M.val.obj (op V)) :
    θ.val.app (op U) (moduleUnitEvaluation g P adj p y) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M') g.geometric p
        (((adj.homEquiv M M') θ).val.app (op V) y) := by
  rw [adj.homEquiv_unit]
  exact (evaluateDirectImageSection_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map θ) p
    ((adj.unit.app M).val.app (op V) y)).symm

/-- Evaluating the unit on a restricted section is evaluating it at the image of the point. -/
theorem moduleUnitEvaluation_pull {V V' : C} {U : D} (f : V' ⟶ V)
    (p : (g.geometric.L.obj (aW V')).obj.obj (op U)) (y : M.val.obj (op V)) :
    moduleUnitEvaluation g P adj p (M.val.map f.op y) =
      moduleUnitEvaluation g P adj ((g.geometric.L.map (aM f)).hom.app (op U) p) y := by
  have h : (adj.unit.app M).val.app (op V') (M.val.map f.op y) =
      ((Sheaf.moduleDirectImage g).obj (P.obj M)).val.map f.op
        ((adj.unit.app M).val.app (op V) y) :=
    PresheafOfModules.naturality_apply (adj.unit.app M).val f.op y
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) g.geometric p) h).trans ?_
  exact evaluateDirectImageSection_section_map g.geometric _ f p _

/-- Evaluating the unit is semilinear over the map of ring sheaves. -/
theorem moduleUnitEvaluation_smul {V : C} {U : D}
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (s : B.obj.obj (op V))
    (y : M.val.obj (op V)) :
    moduleUnitEvaluation g P adj p ((show (ringCatSheaf B).obj.obj (op V) from s) • y) =
      (show (ringCatSheaf B').obj.obj (op U) from
        cotangentPulledBackRingSections g.geometric g.structureMap p s) •
      moduleUnitEvaluation g P adj p y := by
  have h := (ConcreteCategory.hom ((adj.unit.app M).val.app (op V))).map_smul
    (show (ringCatSheaf B).obj.obj (op V) from s) y
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) g.geometric p) h).trans ?_
  exact (evaluateDirectImageSection_linear g (P.obj M) p).2 _ _

/-- Evaluating the unit is additive. -/
theorem moduleUnitEvaluation_add {V : C} {U : D}
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (y z : M.val.obj (op V)) :
    moduleUnitEvaluation g P adj p (y + z) = moduleUnitEvaluation g P adj p y +
      moduleUnitEvaluation g P adj p z := by
  have h := (ConcreteCategory.hom ((adj.unit.app M).val.app (op V))).map_add y z
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) g.geometric p) h).trans ?_
  exact (evaluateDirectImageSection_linear g (P.obj M) p).1 _ _

/-- Evaluating the unit on zero gives zero. -/
theorem moduleUnitEvaluation_zero {V : C} {U : D}
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) :
    moduleUnitEvaluation g P adj p (0 : M.val.obj (op V)) = 0 := by
  have h := moduleUnitEvaluation_add g P adj p (0 : M.val.obj (op V)) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

/-- A sheaf of submodules of a module pull-back which locally contains the evaluations of all
sections of the module is everything. -/
theorem mem_of_moduleUnitEvaluation_mem (S : SheafOfModules.Submodule (P.obj M))
    (hS : ∀ (V : C) (y : M.val.obj (op V)), ∃ R ∈ J V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
      ∀ (U : D) (p : (g.geometric.L.obj (aW V')).obj.obj (op U)),
        moduleUnitEvaluation g P adj p (M.val.map k.op y) ∈ S.obj (op U))
    (U : D) (z : (P.obj M).val.obj (op U)) : z ∈ S.obj (op U) := by
  let N := P.obj M
  let G := Sheaf.moduleDirectImage g
  let X := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj N
  let η := adj.unit.app M
  let T := S.toSheafOfModules
  let ι : T ⟶ N := S.ι
  have : Mono ι := inferInstanceAs (Mono S.ι)
  have : G.IsRightAdjoint := adj.isRightAdjoint
  have hmono : Mono (G.map ι) := inferInstance
  have hinj : ∀ V, Function.Injective ((G.map ι).val.app V) := by
    intro V
    have : Mono ((SheafOfModules.forget _).map (G.map ι)) := inferInstance
    have : Mono (((SheafOfModules.forget _).map (G.map ι)).app V) := inferInstance
    exact (ModuleCat.mono_iff_injective _).1 this
  let XT := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj T
  let ιX : XT ⟶ X := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).map ι
  have ev_ι : ∀ {V : C} {U : D} (p : (g.geometric.L.obj (aW V)).obj.obj (op U))
      (s : (G.obj T).val.obj (op V)),
      evaluateDirectImageSection (F := X) g.geometric p ((G.map ι).val.app (op V) s) =
        ιX.hom.app (op U) (evaluateDirectImageSection (F := XT) g.geometric p s) :=
    fun p s => evaluateDirectImageSection_map g.geometric ιX p s
  have lift_cls : ∀ (V : C) (y : M.val.obj (op V)),
      (∀ (U : D) (p : (g.geometric.L.obj (aW V)).obj.obj (op U)),
        evaluateDirectImageSection (F := X) g.geometric p (η.val.app (op V) y) ∈ S.obj (op U)) →
      ∃ s, (G.map ι).val.app (op V) s = η.val.app (op V) y := by
    intro V y hy
    obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g.geometric X V
    obtain ⟨d, hd⟩ := evaluateDirectImageSection_equiv g.geometric XT V
    let z₀ : (g.geometric.R.obj X).obj.obj (op V) := η.val.app (op V) y
    have hmem : ∀ (U : Dᵒᵖ) (q : (g.geometric.L.obj (aW V)).obj.obj U),
        (e z₀).hom.app U q ∈ S.obj U := by
      intro U q
      rw [he z₀ U.unop q]
      exact hy U.unop q
    let t : g.geometric.L.obj (aW V) ⟶ XT :=
      ⟨{ app := fun U => TypeCat.ofHom fun q => ⟨(e z₀).hom.app U q, hmem U q⟩
         naturality := by
           intro U U' f
           apply ConcreteCategory.hom_ext
           intro q
           refine Subtype.ext ?_
           exact NatTrans.naturality_apply (e z₀).hom f q }⟩
    refine ⟨d.symm t, ?_⟩
    refine evaluateDirectImageSection_ext g.geometric (F := X) fun U p => ?_
    refine (ev_ι p (d.symm t)).trans ?_
    have h1 : evaluateDirectImageSection (F := XT) g.geometric p (d.symm t) =
        t.hom.app (op U) p := by
      rw [← hd, Equiv.apply_symm_apply]
    rw [h1]
    exact he z₀ U p
  have lift : ∀ (V : C) (y : M.val.obj (op V)),
      ∃ s, (G.map ι).val.app (op V) s = η.val.app (op V) y := by
    intro V y
    obtain ⟨R, hR, h₁⟩ := hS V y
    have h₂ : ∀ ⦃V'⦄ (k : V' ⟶ V), R k → ∃ s, (G.map ι).val.app (op V') s =
        (G.obj N).val.map k.op (η.val.app (op V) y) := by
      intro V' k hk
      obtain ⟨s, hs⟩ := lift_cls V' (M.val.map k.op y) (h₁ k hk)
      refine ⟨s, hs.trans ?_⟩
      exact PresheafOfModules.naturality_apply η.val k.op y
    choose s hs using h₂
    have hT : Presieve.IsSheaf J ((G.obj T).val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (GrothendieckTopology.HasSheafCompose.isSheaf _ (G.obj T).isSheaf)
    have hN : Presieve.IsSheaf J ((G.obj N).val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (GrothendieckTopology.HasSheafCompose.isSheaf _ (G.obj N).isSheaf)
    let fam : Presieve.FamilyOfElements
        ((G.obj T).val.presheaf ⋙ forget AddCommGrpCat) R.arrows := fun V' k hk => s k hk
    have compat : fam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁' h₂' e
      apply hinj (op Z)
      have nat : ∀ {Y : C} (g' : Z ⟶ Y) (w : (G.obj T).val.obj (op Y)),
          (G.map ι).val.app (op Z) ((G.obj T).val.map g'.op w) =
            (G.obj N).val.map g'.op ((G.map ι).val.app (op Y) w) :=
        fun g' w => PresheafOfModules.naturality_apply (G.map ι).val g'.op w
      have comp : ∀ {Y : C} (g' : Z ⟶ Y) (f' : Y ⟶ V),
          (G.obj N).val.presheaf.map g'.op
              ((G.obj N).val.presheaf.map f'.op (η.val.app (op V) y)) =
            (G.obj N).val.presheaf.map (g' ≫ f').op (η.val.app (op V) y) := by
        intro Y g' f'
        rw [op_comp, CategoryTheory.Functor.map_comp]
        rfl
      refine (nat g₁ (s f₁ h₁')).trans (Eq.trans ?_ (nat g₂ (s f₂ h₂')).symm)
      rw [hs f₁ h₁', hs f₂ h₂']
      exact (comp g₁ f₁).trans (((congrArg (fun m : Z ⟶ V =>
        (G.obj N).val.presheaf.map m.op (η.val.app (op V) y)) e)).trans (comp g₂ f₂).symm)
    obtain ⟨s₀, hs₀, -⟩ := hT R hR fam compat
    refine ⟨s₀, ?_⟩
    refine (hN R hR).isSeparatedFor.ext fun V' k hk => ?_
    refine (PresheafOfModules.naturality_apply (G.map ι).val k.op s₀).symm.trans ?_
    exact (congrArg ((G.map ι).val.app (op V')) (hs₀ k hk)).trans (hs k hk)
  choose t₀ ht₀ using lift
  let τ : M ⟶ G.obj T :=
    { val :=
        { app := fun V => ModuleCat.ofHom (X := M.val.obj V) (Y := (G.obj T).val.obj V)
            { toFun := t₀ V.unop
              map_add' := fun x y => by
                apply hinj V
                have e : (G.map ι).val.app V (t₀ V.unop x + t₀ V.unop y) =
                    (G.map ι).val.app V (t₀ V.unop x) + (G.map ι).val.app V (t₀ V.unop y) :=
                  ((G.map ι).val.app V).hom.map_add _ _
                refine (ht₀ V.unop (x + y)).trans (Eq.trans ?_ e.symm)
                rw [ht₀, ht₀]
                exact (η.val.app V).hom.map_add x y
              map_smul' := fun r x => by
                apply hinj V
                have e : (G.map ι).val.app V (r • t₀ V.unop x) =
                    r • (G.map ι).val.app V (t₀ V.unop x) :=
                  ((G.map ι).val.app V).hom.map_smul _ _
                refine (ht₀ V.unop (r • x)).trans (Eq.trans ?_ e.symm)
                rw [ht₀]
                exact (η.val.app V).hom.map_smul r x }
          naturality := fun {V W} f => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            show t₀ W.unop (M.val.map f x) = (G.obj T).val.map f (t₀ V.unop x)
            apply hinj W
            refine (ht₀ W.unop _).trans (Eq.trans ?_
              (PresheafOfModules.naturality_apply (G.map ι).val f _).symm)
            rw [ht₀]
            exact PresheafOfModules.naturality_apply η.val f x } }
  have hτ : τ ≫ G.map ι = η := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ht₀ V.unop x
  have hsec : (adj.homEquiv M T).symm τ ≫ ι = 𝟙 N := by
    rw [← adj.homEquiv_naturality_right_symm, hτ, adj.homEquiv_symm_apply]
    exact adj.left_triangle_components M
  have e : ι.val.app (op U) (((adj.homEquiv M T).symm τ).val.app (op U) z) = z :=
    congrArg (fun m : N ⟶ N => m.val.app (op U) z) hsec
  rw [← e]
  exact (((adj.homEquiv M T).symm τ).val.app (op U) z).2

end HodgeAtoms
