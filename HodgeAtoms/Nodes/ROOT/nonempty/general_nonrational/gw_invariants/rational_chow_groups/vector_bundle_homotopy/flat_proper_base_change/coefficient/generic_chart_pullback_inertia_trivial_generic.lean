module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.dm_separated_finite_self_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_base_change_rep
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory


namespace HodgeAtoms.Stack

universe u

/-- Step of `genericChartPullbackSpreadSpaceRep`: the inertia of the pullback
stack of `q` along the étale chart `aV` is trivial over the generic point of
`U_V`, in the strong form spreading needs: over every field extension of the
residue field at the generic point. Concretely, for every such extension
`M`, every object of the 2-fibre product over `Spec M` whose second component
is the generic-point morphism composed with `Spec M ⟶ Spec (residue field)`
has only the identity automorphism. This holds because the nonidentity
inertia of the fibre over the residue field is finite over that field, it is
empty after base change along `a` to `Lf` since that fibre is represented by
the scheme `Tgen` (hypothesis `Rgen`/`egen`) and a scheme has only identity
inertia, a finite stack over a field empty after a field-extension base
change is empty, and an empty stack stays empty after base change to `M`. -/
@[blueprint "generic_chart_pullback_inertia_trivial_generic"]
theorem genericChartPullbackInertiaTrivialGeneric {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (Lf : Type u) [Field Lf]
    (a : U_V.residueField (genericPoint U_V) →+* Lf)
    (Rgen : SpaceRep q.left
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V.fromSpecResidueField (genericPoint U_V)))))))
    (Tgen : Scheme.{u}) (egen : yoneda.obj Tgen ≅ Rgen.space)
    (hfinGen : IsFinite (yoneda.preimage (egen.hom ≫ Rgen.toBase))) :
    ∀ (M : Type u) [Field M]
        (b : U_V.residueField (genericPoint U_V) →+* M)
        (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV).obj
          ⟨op (Spec (CommRingCat.of M))⟩),
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV).app
            ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj x =
          ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom b) ≫
              U_V.fromSpecResidueField (genericPoint U_V))) →
        ∀ α : x ⟶ x, α = 𝟙 x := by
  classical
  intro M _ b x hx α
  haveI : IsDiscrete ((schemeStack U_V).toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of M))⟩) :=
    inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj U_V)).obj ⟨op (Spec (CommRingCat.of M))⟩))
  have hαsnd : α.snd = 𝟙 x.snd := Subsingleton.elim _ _
  -- A common algebraically closed field receiving `Lf` and `M` over `κ`.
  set κ := ↥(U_V.residueField (genericPoint U_V)) with hκdef
  letI : Algebra κ M := b.toAlgebra
  letI : Algebra κ Lf := a.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct κ M Lf)
  let Ω0 := TensorProduct κ M Lf ⧸ m
  letI : Field Ω0 := Ideal.Quotient.field m
  let φM0 : M →+* Ω0 :=
    (Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeLeft (R := κ) (S := κ) (A := M) (B := Lf)).toRingHom
  let φLf0 : Lf →+* Ω0 :=
    (Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight (R := κ) (A := M) (B := Lf)).toRingHom
  have hcompat0 : φM0.comp b = φLf0.comp a := by
    ext k
    have hb : b k = algebraMap κ M k := by rw [RingHom.algebraMap_toAlgebra]
    have ha : a k = algebraMap κ Lf k := by rw [RingHom.algebraMap_toAlgebra]
    show (Ideal.Quotient.mk m)
        (Algebra.TensorProduct.includeLeft (R := κ) (S := κ) (A := M) (B := Lf) (b k)) =
      (Ideal.Quotient.mk m)
        (Algebra.TensorProduct.includeRight (R := κ) (A := M) (B := Lf) (a k))
    rw [hb, ha, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply,
      ← Algebra.TensorProduct.algebraMap_apply,
      ← Algebra.TensorProduct.algebraMap_apply']
  let Ω := AlgebraicClosure Ω0
  let φM : M →+* Ω := (algebraMap Ω0 Ω).comp φM0
  let φLf : Lf →+* Ω := (algebraMap Ω0 Ω).comp φLf0
  have hcompat : φM.comp b = φLf.comp a := by
    ext k
    exact congrArg (algebraMap Ω0 Ω) (RingHom.congr_fun hcompat0 k)
  have hsΩM : Spec.map (CommRingCat.ofHom φM) ≫
        (Spec.map (CommRingCat.ofHom b) ≫ U_V.fromSpecResidueField (genericPoint U_V)) =
      Spec.map (CommRingCat.ofHom (φM.comp b)) ≫
        U_V.fromSpecResidueField (genericPoint U_V) := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  have hsΩLf : Spec.map (CommRingCat.ofHom φLf) ≫
        (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) =
      Spec.map (CommRingCat.ofHom (φM.comp b)) ≫
        U_V.fromSpecResidueField (genericPoint U_V) := by
    rw [← Category.assoc, ← Spec.map_comp]
    show Spec.map (CommRingCat.ofHom (φLf.comp a)) ≫
        U_V.fromSpecResidueField (genericPoint U_V) = _
    rw [hcompat]
  -- Restrict `x` and `α` to `Spec Ω`.
  set xΩ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q.left aV
    (Spec.map (CommRingCat.ofHom φM)).op).obj x with hxΩdef
  set αΩ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q.left aV
    (Spec.map (CommRingCat.ofHom φM)).op).map α with hαΩdef
  have hxΩfst : xΩ.fst = (W.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj x.fst := rfl
  have hαΩfst : αΩ.fst = (W.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.map α.fst := rfl
  have hxΩsndval : xΩ.snd = ULift.up (Discrete.mk
      (Spec.map (CommRingCat.ofHom (φM.comp b)) ≫
        U_V.fromSpecResidueField (genericPoint U_V))) := by
    have h1 : xΩ.snd = ((schemeStack U_V).toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj x.snd := rfl
    have hx' : x.snd = ULift.up (Discrete.mk
        (Spec.map (CommRingCat.ofHom b) ≫
          U_V.fromSpecResidueField (genericPoint U_V))) := hx
    rw [h1, hx']
    have h2 : ((schemeStack U_V).toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom b) ≫
          U_V.fromSpecResidueField (genericPoint U_V)))) =
      ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom φM) ≫
        (Spec.map (CommRingCat.ofHom b) ≫
          U_V.fromSpecResidueField (genericPoint U_V)))) := rfl
    rw [h2, hsΩM]
  -- Base-change the representing scheme from `Spec Lf` to `Spec Ω`.
  obtain ⟨RΩ, eΩ, -, -⟩ := spaceRep_pointTrans_baseChange_rep q.left
    (Spec.map (CommRingCat.ofHom φLf))
    (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
      ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V))))))
    Rgen Tgen egen hfinGen
  set βΩ' := ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
      ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V)))))).app
      ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
    (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom φLf)))) with hβΩ'def
  have hβΩ' : βΩ' = (V.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φLf)).op.toLoc).toFunctor.obj
      ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V))))) := by
    rw [hβΩ'def]
    simp [pointTrans, Pseudofunctor.yonedaPullbackObj_app,
      Pseudofunctor.yonedaPullbackApp]
  have hschemeObj : ((schemeStack U_V).toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom φLf)).op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V)))) =
      ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom (φM.comp b)) ≫
        U_V.fromSpecResidueField (genericPoint U_V))) := by
    have h : ∀ t : Spec (CommRingCat.of Lf) ⟶ U_V,
        ((schemeStack U_V).toSchPseudofunctor.map
          (Spec.map (CommRingCat.ofHom φLf)).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk t)) =
        ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom φLf) ≫ t)) := fun t => rfl
    rw [h, hsΩLf]
  set θ : βΩ' ≅ (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom (φM.comp b)) ≫
        U_V.fromSpecResidueField (genericPoint U_V)))) :=
    eqToIso hβΩ' ≪≫
      ((Cat.Hom.toNatIso (aV.naturality
        (Spec.map (CommRingCat.ofHom φLf)).op.toLoc)).app
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V))))).symm ≪≫
      eqToIso (congrArg (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        hschemeObj) with hθdef
  have htΩeq : ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))) =
      (V.W.toStack.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of Ω))).op.toLoc).toFunctor.obj
        βΩ' := by
    simp [pointTrans, Pseudofunctor.yonedaPullbackObj_app,
      Pseudofunctor.yonedaPullbackApp]
  set iso_t : ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))) ≅ βΩ' :=
    eqToIso htΩeq ≪≫
      (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
        ⟨op (Spec (CommRingCat.of Ω))⟩)).app βΩ' with hiso_tdef
  -- The object of the `Ω`-fibre attached to `xΩ`, and the automorphism from `αΩ`.
  set ciso : (q.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj xΩ.fst ≅
      ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of Ω))))) :=
    xΩ.iso ≪≫ eqToIso (congrArg (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      hxΩsndval) ≪≫ θ.symm ≪≫ iso_t.symm with hcisodef
  set c : CategoryTheory.Limits.CategoricalPullback (q.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor
      ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor :=
    ⟨xΩ.fst, _, ciso⟩ with hcdef
  have hαΩsnd : αΩ.snd = 𝟙 xΩ.snd := by
    have h : αΩ.snd = ((schemeStack U_V).toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.map α.snd := rfl
    rw [h, hαsnd]
    simp only [CategoryTheory.Functor.map_id]
    rfl
  letI : Category.{u, u + 1}
      ↥((schemeStack (Spec (CommRingCat.of Ω))).toSchPseudofunctor.obj
        ⟨op (Spec (CommRingCat.of Ω))⟩) :=
    ((schemeStack (Spec (CommRingCat.of Ω))).toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of Ω))⟩).str
  have hγw : (q.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map αΩ.fst ≫
        c.iso.hom =
      c.iso.hom ≫ ((pointTrans V.W.toStack.toSchPseudofunctor
        (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (𝟙 c.snd) := by
    have hciso_hom : c.iso.hom = xΩ.iso.hom ≫
        eqToHom (congrArg (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          hxΩsndval) ≫ θ.inv ≫ iso_t.inv := rfl
    rw [hciso_hom, ← Category.assoc, αΩ.w, hαΩsnd]
    have h1 : (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (𝟙 xΩ.snd) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have h2 : ((pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Ω)) βΩ').app
        ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (𝟙 c.snd) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [h1, h2]
    exact (congrArg (fun f => f ≫
      eqToHom (congrArg (aV.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        hxΩsndval) ≫ θ.inv ≫ iso_t.inv)
      (CategoryTheory.Category.comp_id _)).trans
      (CategoryTheory.Category.comp_id _).symm
  set γHom : CategoryTheory.Limits.CategoricalPullback.Hom c c :=
    CategoryTheory.Limits.CategoricalPullback.Hom.mk αΩ.fst (𝟙 c.snd) hγw with hγdef
  haveI : (RΩ.equiv (op (Spec (CommRingCat.of Ω)))).IsEquivalence := RΩ.isEquivalence _
  set EΩ := (RΩ.equiv (op (Spec (CommRingCat.of Ω)))).asEquivalence with hEΩdef
  set dΩ := EΩ.inverse.obj c with hdΩdef
  set εΩ := EΩ.counitIso.app c with hεΩdef
  have hγ0id : EΩ.inverse.map γHom = 𝟙 dΩ := by
    haveI : IsDiscrete ((Pseudofunctor.ofPresheaf RΩ.space).obj
        ⟨op (Spec (CommRingCat.of Ω))⟩) := inferInstance
    exact Subsingleton.elim _ _
  have hγHom_id : γHom = CategoryTheory.Limits.CategoricalPullback.Hom.mk
      (𝟙 c.fst) (𝟙 c.snd) (by
        exact (congrArg (· ≫ c.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
          ((CategoryTheory.Category.id_comp _).trans
            ((congrArg (c.iso.hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
              (CategoryTheory.Category.comp_id _)).symm)) := by
    have hnat : EΩ.functor.map (EΩ.inverse.map γHom) ≫ εΩ.hom =
        εΩ.hom ≫ γHom := EΩ.counitIso.hom.naturality γHom
    rw [hγ0id] at hnat
    have e2 : εΩ.hom = εΩ.hom ≫ γHom :=
      (CategoryTheory.Category.id_comp _).symm.trans
        ((congrArg (· ≫ εΩ.hom) (CategoryTheory.Functor.map_id _ _)).symm.trans hnat)
    apply (cancel_epi εΩ.hom).mp
    rw [← e2]
    exact (CategoryTheory.Category.comp_id _).symm
  have hαΩfst_id : αΩ.fst = 𝟙 xΩ.fst := by
    have h := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hγHom_id
    simpa [hγdef, hcdef] using h
  have hαfstΩ : (W.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.map α.fst =
      𝟙 ((W.W.toStack.toSchPseudofunctor.map
        (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj x.fst) := by
    rw [← hαΩfst]
    exact hαΩfst_id
  -- Descent: `α.fst` is tracked by the finite inertia scheme of `x.fst`.
  have hschemePt_ulift : ∀ {T : Scheme.{u}} {d : Schemeᵒᵖ} (w : d.unop ⟶ T),
      schemePt w = ULift.up (Discrete.mk w) := by
    intro T d w
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) d).injective
    rw [objEquiv_schemePt]
    rfl
  set x1 := x.fst with hx1def
  set aMap : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of M))) W.W.toStack :=
    (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of M)) W.W.toStack).inverse.obj x1
    with haMapdef
  have hpoint : ∀ (S : Scheme.{u}) (g : S ⟶ Spec (CommRingCat.of M)),
      ((aMap.app ⟨op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk g))) =
        (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x1 := by
    intro S g
    have hObjFun := congrArg (fun e => e.obj x1)
      (StackInGroupoids.yonedaEquiv_inverse (Spec (CommRingCat.of M)) W.W.toStack)
    have hObj : (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of M))
          W.W.toStack).inverse.obj x1 =
        CategoryTheory.Pseudofunctor.yonedaPullbackObj
          W.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of M)) x1 :=
      hObjFun.trans (CategoryTheory.Pseudofunctor.yonedaPullback_obj ..)
    rw [haMapdef, hObj]
    exact (congrArg (fun F : (Pseudofunctor.ofPresheaf (yoneda.obj (Spec (CommRingCat.of M)))).obj
          ⟨op S⟩ ⟶ W.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ =>
        F.toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ Spec (CommRingCat.of M))) from ⟨⟨g⟩⟩))
      (CategoryTheory.Pseudofunctor.yonedaPullbackObj_app ..)).trans
      (CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj ..)
  have hWDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack W.W.toStack := by
    simpa [dmFiniteTypeProperStacks] using closedSubstack_is_delignemumford S W
  obtain ⟨Rdiag, -⟩ := (hWDM.isAlgebraicStack.diagonal (Spec (CommRingCat.of M)) aMap).2.2
    (Spec (CommRingCat.of M)) aMap
  have hfinPres : MorphismProperty.presheaf (@IsFinite) Rdiag.isomToBase :=
    dmSeparated_finiteSelfIsom (W.W.toStackOver S) (closedSubstack_is_delignemumford S W)
      (closedSubstack_is_separated S W) (Spec (CommRingCat.of M)) aMap Rdiag
  obtain ⟨I', eI', hfinI'⟩ :=
    (IntegralSubstack.finite_presheaf_iff Rdiag.isomToBase).mp hfinPres
  set pI' : I' ⟶ Spec (CommRingCat.of M) :=
    yoneda.preimage (eI'.hom ≫ Rdiag.isomToBase) with hpI'def
  haveI : IsAffine I' := by
    haveI : IsFinite pI' := hfinI'
    haveI : IsAffineHom pI' := inferInstance
    exact isAffine_of_isAffineHom pI'
  set Φiso : (W.W.toStack.toSchPseudofunctor.map
      (𝟙 (Spec (CommRingCat.of M))).op.toLoc).toFunctor.obj x1 ≅ x1 :=
    (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
      ⟨op (Spec (CommRingCat.of M))⟩)).app x1 with hΦdef
  have hId : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) =
      (W.W.toStack.toSchPseudofunctor.map
        (𝟙 (Spec (CommRingCat.of M))).op.toLoc).toFunctor.obj x1 :=
    (congrArg (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
      (hschemePt_ulift (𝟙 (Spec (CommRingCat.of M))))).trans
      (hpoint (Spec (CommRingCat.of M)) (𝟙 (Spec (CommRingCat.of M))))
  set αiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
      (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) :=
    eqToIso hId ≪≫ asIso (Φiso.hom ≫ α.fst ≫ Φiso.inv) ≪≫ eqToIso hId.symm with hαisodef
  have hαiso_hom : αiso.hom =
      eqToHom hId ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ eqToHom hId.symm := by
    simp only [hαisodef, Iso.trans_hom, eqToIso, CategoryTheory.asIso_hom]
    exact congrArg (fun f => eqToHom hId ≫ f)
      ((CategoryTheory.Category.assoc _ _ _).trans
        (congrArg (Φiso.hom ≫ ·) (CategoryTheory.Category.assoc _ _ _)))
  -- Space points from automorphisms, isomSpace points, and scheme points.
  have hy_of : ∀ ιiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))),
      ∃ y : Rdiag.space.obj (op (Spec (CommRingCat.of M))),
        Rdiag.toSource.app _ y = 𝟙 (Spec (CommRingCat.of M)) ∧
        Rdiag.toBase.app _ y = 𝟙 (Spec (CommRingCat.of M)) ∧
        Nonempty (Rdiag.objOf y ≅ ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
          schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩) := by
    intro ιiso
    set cι : CategoryTheory.Limits.CategoricalPullback
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor :=
      ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
        schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩ with hcιdef
    have hsrc : Rdiag.toSource.app _ (Rdiag.pointOf cι) =
        𝟙 (Spec (CommRingCat.of M)) := by
      rw [Rdiag.toSource_pointOf]
      exact objEquiv_schemePt (𝟙 (Spec (CommRingCat.of M)))
    have hbase : Rdiag.toBase.app _ (Rdiag.pointOf cι) =
        𝟙 (Spec (CommRingCat.of M)) := by
      rw [Rdiag.toBase_pointOf]
      exact objEquiv_schemePt (𝟙 (Spec (CommRingCat.of M)))
    have hiso : Nonempty (Rdiag.objOf (Rdiag.pointOf cι) ≅ cι) :=
      (Rdiag.pointOf_eq_iff).mp (by rw [Rdiag.pointOf_objOf])
    exact ⟨Rdiag.pointOf cι, hsrc, hbase, by
      rw [hcιdef] at hiso
      exact hiso⟩
  have hz_of_y : ∀ (y : Rdiag.space.obj (op (Spec (CommRingCat.of M)))),
      Rdiag.toSource.app _ y = Rdiag.toBase.app _ y →
      ∃ z : Rdiag.isomSpace.obj (op (Spec (CommRingCat.of M))),
        (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app _ z = y := by
    intro y hy
    refine ⟨(CategoryTheory.Limits.PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj
        (op (Spec (CommRingCat.of M)))) Rdiag.toSource Rdiag.toBase).inv
        ((CategoryTheory.Limits.Types.equalizerIso (Rdiag.toSource.app _) (Rdiag.toBase.app _)).inv ⟨y, hy⟩), ?_⟩
    have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
      (CategoryTheory.Limits.PreservesEqualizer.iso_inv_ι ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj
        (op (Spec (CommRingCat.of M)))) Rdiag.toSource Rdiag.toBase)
      ((CategoryTheory.Limits.Types.equalizerIso (Rdiag.toSource.app _) (Rdiag.toBase.app _)).inv ⟨y, hy⟩)
    rw [CategoryTheory.comp_apply] at h1
    have hEvMap := ConcreteCategory.congr_hom (CC := fun X => X)
      (evaluation_obj_map (C := Scheme.{u}ᵒᵖ) (D := Type u)
        (X := op (Spec (CommRingCat.of M)))
        (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase))
      ((CategoryTheory.Limits.PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj
        (op (Spec (CommRingCat.of M)))) Rdiag.toSource Rdiag.toBase).inv
        ((CategoryTheory.Limits.Types.equalizerIso (Rdiag.toSource.app _) (Rdiag.toBase.app _)).inv ⟨y, hy⟩))
    have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
      (CategoryTheory.Limits.Types.equalizerIso_inv_comp_ι (Rdiag.toSource.app _) (Rdiag.toBase.app _)) ⟨y, hy⟩
    rw [CategoryTheory.comp_apply] at h2
    exact (hEvMap.symm.trans h1).trans h2
  have hisomToBase : ∀ z : Rdiag.isomSpace.obj (op (Spec (CommRingCat.of M))),
      Rdiag.isomToBase.app _ z =
        Rdiag.toBase.app _ ((CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app _ z) := by
    intro z
    have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
      (congrArg (fun φ : Rdiag.isomSpace ⟶ yoneda.obj (Spec (CommRingCat.of M)) =>
        φ.app (op (Spec (CommRingCat.of M)))) (SpaceRep.isomToBase_eq Rdiag)) z
    refine h1.trans ?_
    exact CategoryTheory.comp_apply
      (f := (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app
        (op (Spec (CommRingCat.of M))))
      (g := Rdiag.toBase.app (op (Spec (CommRingCat.of M)))) z
  have hσ_of : ∀ z : Rdiag.isomSpace.obj (op (Spec (CommRingCat.of M))),
      Rdiag.isomToBase.app _ z = 𝟙 (Spec (CommRingCat.of M)) →
      ∃ σ : Spec (CommRingCat.of M) ⟶ I',
        eI'.hom.app _ σ = z ∧ σ ≫ pI' = 𝟙 (Spec (CommRingCat.of M)) := by
    intro z hz
    have hzeq : eI'.hom.app _ (eI'.inv.app _ z) = z := by
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app eI'.inv_hom_id (op (Spec (CommRingCat.of M)))) z
      simpa using h
    refine ⟨eI'.inv.app _ z, hzeq, ?_⟩
    have hnat : yoneda.map (eI'.inv.app _ z ≫ pI') =
        𝟙 (yoneda.obj (Spec (CommRingCat.of M))) := by
      apply (CategoryTheory.yonedaEquiv (X := Spec (CommRingCat.of M))
        (F := yoneda.obj (Spec (CommRingCat.of M)))).injective
      show (yoneda.map (eI'.inv.app _ z ≫ pI')).app _ (𝟙 (Spec (CommRingCat.of M))) =
        CategoryTheory.NatTrans.app (𝟙 (yoneda.obj (Spec (CommRingCat.of M))))
          (op (Spec (CommRingCat.of M))) (𝟙 (Spec (CommRingCat.of M)))
      have hσapp : (yoneda.map (eI'.inv.app _ z)).app (op (Spec (CommRingCat.of M)))
          (𝟙 (Spec (CommRingCat.of M))) = eI'.inv.app _ z :=
        CategoryTheory.Category.id_comp (eI'.inv.app _ z)
      have step1 : (yoneda.map (eI'.inv.app _ z ≫ pI')).app
            (op (Spec (CommRingCat.of M))) (𝟙 (Spec (CommRingCat.of M))) =
          (yoneda.map pI').app (op (Spec (CommRingCat.of M)))
            (eI'.inv.app _ z) := by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.NatTrans.comp_app]
        exact (CategoryTheory.comp_apply _ _ _).trans (congrArg _ hσapp)
      have step2 : (yoneda.map pI').app (op (Spec (CommRingCat.of M)))
            (eI'.inv.app _ z) =
          CategoryTheory.NatTrans.app (𝟙 (yoneda.obj (Spec (CommRingCat.of M))))
            (op (Spec (CommRingCat.of M))) (𝟙 (Spec (CommRingCat.of M))) := by
        rw [hpI'def, CategoryTheory.yoneda.map_preimage, CategoryTheory.NatTrans.comp_app]
        exact (CategoryTheory.comp_apply _ _ _).trans ((congrArg _ hzeq).trans hz)
      exact step1.trans step2
    have h2 := congrArg (fun φ : yoneda.obj (Spec (CommRingCat.of M)) ⟶
        yoneda.obj (Spec (CommRingCat.of M)) =>
      φ.app (op (Spec (CommRingCat.of M))) (𝟙 (Spec (CommRingCat.of M)))) hnat
    have h3 : (yoneda.map (eI'.inv.app _ z ≫ pI')).app (op (Spec (CommRingCat.of M)))
        (𝟙 (Spec (CommRingCat.of M))) = eI'.inv.app _ z ≫ pI' := by simp
    simp only [CategoryTheory.NatTrans.id_app, CategoryTheory.id_apply] at h2
    exact h3.symm.trans h2
  obtain ⟨y_α, hyα1, hyα2, ⟨εα⟩⟩ := hy_of αiso
  obtain ⟨z_α, hιzα⟩ := hz_of_y y_α (hyα1.trans hyα2.symm)
  have hzα_toBase : Rdiag.isomToBase.app _ z_α = 𝟙 (Spec (CommRingCat.of M)) := by
    rw [hisomToBase, hιzα, hyα2]
  obtain ⟨σ_α, hσ_α_eq, hσ_αp⟩ := hσ_of z_α hzα_toBase
  obtain ⟨y1, hy11, hy12, ⟨ε1⟩⟩ := hy_of (Iso.refl _)
  obtain ⟨z1, hιz1⟩ := hz_of_y y1 (hy11.trans hy12.symm)
  have hz1_toBase : Rdiag.isomToBase.app _ z1 = 𝟙 (Spec (CommRingCat.of M)) := by
    rw [hisomToBase, hιz1, hy12]
  obtain ⟨σ1, hσ1_eq, hσ1p⟩ := hσ_of z1 hz1_toBase
  -- Restriction of space points to `Spec Ω`.
  have hfst_eq : ∀ ιiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
        (Spec.map (CommRingCat.ofHom φM)).op).obj
        ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))),
          ιiso⟩).fst =
      schemePt (Spec.map (CommRingCat.ofHom φM)) := by
    intro ιiso
    show ((schemeStack (Spec (CommRingCat.of M))).toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj
      (schemePt (𝟙 (Spec (CommRingCat.of M)))) = _
    rw [schemePt_map]
    exact schemePt_ext (by simp)
  have hsnd_eq : ∀ ιiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
        (Spec.map (CommRingCat.ofHom φM)).op).obj
        ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))),
          ιiso⟩).snd =
      schemePt (Spec.map (CommRingCat.ofHom φM)) := by
    intro ιiso
    show ((schemeStack (Spec (CommRingCat.of M))).toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj
      (schemePt (𝟙 (Spec (CommRingCat.of M)))) = _
    rw [schemePt_map]
    exact schemePt_ext (by simp)
  have hobjOf_restrict : ∀ (ιiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
        (schemePt (𝟙 (Spec (CommRingCat.of M)))))
      (y : Rdiag.space.obj (op (Spec (CommRingCat.of M))))
      (ε : Rdiag.objOf y ≅ ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
        schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩),
      Nonempty (Rdiag.objOf (Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y) ≅
        ⟨schemePt (Spec.map (CommRingCat.ofHom φM)),
          schemePt (Spec.map (CommRingCat.ofHom φM)),
          eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hfst_eq ιiso).symm) ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
              (Spec.map (CommRingCat.ofHom φM)).op).obj
              ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso ≪≫
            eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
              (hsnd_eq ιiso))⟩) := by
    intro ιiso y ε
    have hν : (Rdiag.equiv (op (Spec (CommRingCat.of Ω)))).obj
        (((Pseudofunctor.ofPresheaf Rdiag.space).map
          (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk y))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
          (Spec.map (CommRingCat.ofHom φM)).op).obj (Rdiag.objOf y) :=
      (Rdiag.naturality (Spec.map (CommRingCat.ofHom φM)).op).app
        (ULift.up (Discrete.mk y))
    refine ⟨eqToIso ((Rdiag.objOf_eq _).trans (congrArg _ (rfl :
        ULift.up (Discrete.mk (Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y)) = ((Pseudofunctor.ofPresheaf Rdiag.space).map (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.obj (ULift.up (Discrete.mk y))))) ≪≫
      hν ≪≫
      Functor.mapIso (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
        (Spec.map (CommRingCat.ofHom φM)).op) ε ≪≫
      ⟨⟨eqToHom (hfst_eq ιiso), eqToHom (hsnd_eq ιiso), by
          calc (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (eqToHom (hfst_eq ιiso)) ≫
                (eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hfst_eq ιiso).symm) ≪≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso ≪≫
                  eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                    (hsnd_eq ιiso))).hom
              = eqToHom (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hfst_eq ιiso)) ≫
                (eqToHom (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hfst_eq ιiso).symm) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom ≫
                eqToHom (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hsnd_eq ιiso))) := by
                exact congrArg (· ≫ _) (CategoryTheory.eqToHom_map _ _)
            _ = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom ≫
                eqToHom (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hsnd_eq ιiso)) := by
                rw [← CategoryTheory.Category.assoc, eqToHom_trans, eqToHom_refl,
                  CategoryTheory.Category.id_comp]
            _ = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom ≫
                (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                  (eqToHom (hsnd_eq ιiso)) := by
                exact congrArg (_ ≫ ·) (CategoryTheory.eqToHom_map _ _).symm⟩,
        ⟨eqToHom (hfst_eq ιiso).symm, eqToHom (hsnd_eq ιiso).symm,
          by
          calc (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (eqToHom (hfst_eq ιiso).symm) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom
              = eqToHom (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hfst_eq ιiso).symm) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom := by
                exact congrArg (· ≫ _) (CategoryTheory.eqToHom_map _ _)
            _ = (eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hfst_eq ιiso).symm) ≪≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                    (Spec.map (CommRingCat.ofHom φM)).op).obj
                    ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso ≪≫
                  eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                    (hsnd_eq ιiso))).hom ≫
                (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                  (eqToHom (hsnd_eq ιiso).symm) := by
                have hB : eqToHom (congrArg
                      (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                      (hsnd_eq ιiso)) ≫
                    (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                      (eqToHom (hsnd_eq ιiso).symm) = 𝟙 _ :=
                  (congrArg (fun f => eqToHom (congrArg
                      (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                      (hsnd_eq ιiso)) ≫ f) (CategoryTheory.eqToHom_map _ _)).trans
                    ((CategoryTheory.eqToHom_trans _ _).trans
                      (CategoryTheory.eqToHom_refl _ _))
                calc eqToHom (congrArg
                      (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                      (hfst_eq ιiso).symm) ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                      (Spec.map (CommRingCat.ofHom φM)).op).obj
                      ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                        schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom
                    = (eqToHom (congrArg
                        (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                        (hfst_eq ιiso).symm) ≫
                      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                        (Spec.map (CommRingCat.ofHom φM)).op).obj
                        ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                          schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom) ≫
                      𝟙 _ :=
                      (CategoryTheory.Category.comp_id _).symm
                  _ = (eqToHom (congrArg
                        (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                        (hfst_eq ιiso).symm) ≫
                      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                        (Spec.map (CommRingCat.ofHom φM)).op).obj
                        ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                          schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom) ≫
                      (eqToHom (congrArg
                          (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                          (hsnd_eq ιiso)) ≫
                        (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                          (eqToHom (hsnd_eq ιiso).symm)) :=
                      congrArg (_ ≫ ·) hB.symm
                  _ = (eqToIso (congrArg
                        (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                        (hfst_eq ιiso).symm) ≪≫
                        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
                          (Spec.map (CommRingCat.ofHom φM)).op).obj
                          ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                            schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso ≪≫
                        eqToIso (congrArg
                          (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                          (hsnd_eq ιiso))).hom ≫
                      (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                        (eqToHom (hsnd_eq ιiso).symm) :=
                      by
                        rw [Iso.trans_hom, Iso.trans_hom]
                        simp only [eqToIso]
                        set eqA := eqToHom (congrArg
                          (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                          (hfst_eq ιiso).symm) with heqA
                        set eqB := eqToHom (congrArg
                          (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                          (hsnd_eq ιiso)) with heqB
                        set isoHom := ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                          aMap aMap (Spec.map (CommRingCat.ofHom φM)).op).obj
                            ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
                              schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom
                          with hisoHom
                        set Fmap := (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                          (eqToHom (hsnd_eq ιiso).symm) with hFmap
                        calc (eqA ≫ isoHom) ≫ (eqB ≫ Fmap)
                            = ((eqA ≫ isoHom) ≫ eqB) ≫ Fmap :=
                              (CategoryTheory.Category.assoc _ _ _).symm
                          _ = (eqA ≫ (isoHom ≫ eqB)) ≫ Fmap :=
                              congrArg (· ≫ Fmap) (CategoryTheory.Category.assoc _ _ _)⟩,
        by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · exact (eqToHom_trans (hfst_eq ιiso)
              (hfst_eq ιiso).symm).trans (eqToHom_refl _ _)
          · exact (eqToHom_trans (hsnd_eq ιiso)
              (hsnd_eq ιiso).symm).trans (eqToHom_refl _ _),
        by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · exact (eqToHom_trans (hfst_eq ιiso).symm
              (hfst_eq ιiso)).trans (eqToHom_refl _ _)
          · exact (eqToHom_trans (hsnd_eq ιiso).symm
              (hsnd_eq ιiso)).trans (eqToHom_refl _ _)⟩⟩
  have hmapα' : (W.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.map αiso.hom = 𝟙 _ := by
    set F := (W.W.toStack.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor with hFdef
    have hconjΦ : eqToHom hId ≫ Φiso.hom ≫ Φiso.inv ≫ eqToHom hId.symm = 𝟙 _ :=
      (congrArg (eqToHom hId ≫ ·)
        (CategoryTheory.Category.assoc Φiso.hom Φiso.inv (eqToHom hId.symm)).symm).trans
      ((congrArg (fun f => eqToHom hId ≫ f ≫ eqToHom hId.symm)
        (Iso.hom_inv_id Φiso)).trans
      ((congrArg (eqToHom hId ≫ ·) (CategoryTheory.Category.id_comp _)).trans
        ((CategoryTheory.eqToHom_trans _ _).trans (CategoryTheory.eqToHom_refl _ _))))
    rw [hαiso_hom]
    calc F.map (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ eqToHom hId.symm)
        = F.map (eqToHom hId) ≫ F.map Φiso.hom ≫ F.map α.fst ≫ F.map Φiso.inv ≫
          F.map (eqToHom hId.symm) := by
          exact (CategoryTheory.Functor.map_comp _ _ _).trans
            (congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp _ _ _).trans
                (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _))))))
      _ = F.map (eqToHom hId) ≫ F.map Φiso.hom ≫ 𝟙 _ ≫ F.map Φiso.inv ≫
          F.map (eqToHom hId.symm) :=
          congrArg (fun f => F.map (eqToHom hId) ≫ F.map Φiso.hom ≫ f ≫
            F.map Φiso.inv ≫ F.map (eqToHom hId.symm)) hαfstΩ
      _ = F.map (eqToHom hId) ≫ F.map Φiso.hom ≫ F.map Φiso.inv ≫
          F.map (eqToHom hId.symm) :=
          congrArg (fun f => F.map (eqToHom hId) ≫ F.map Φiso.hom ≫ f)
            (CategoryTheory.Category.id_comp _)
      _ = F.map (eqToHom hId ≫ Φiso.hom ≫ Φiso.inv ≫ eqToHom hId.symm) :=
          (congrArg (fun f => F.map (eqToHom hId) ≫ f)
            ((CategoryTheory.Functor.map_comp F Φiso.hom
                (Φiso.inv ≫ eqToHom hId.symm)).trans
              (congrArg (F.map Φiso.hom ≫ ·)
                (CategoryTheory.Functor.map_comp F Φiso.inv
                  (eqToHom hId.symm)))).symm).trans
          (CategoryTheory.Functor.map_comp F (eqToHom hId)
            (Φiso.hom ≫ Φiso.inv ≫ eqToHom hId.symm)).symm
      _ = 𝟙 _ :=
          (congrArg F.map hconjΦ).trans (CategoryTheory.Functor.map_id _ _)
  have hc'_eq :
      (⟨schemePt (Spec.map (CommRingCat.ofHom φM)),
        schemePt (Spec.map (CommRingCat.ofHom φM)),
        eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (hfst_eq αiso).symm) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
            (Spec.map (CommRingCat.ofHom φM)).op).obj
            ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
              schemePt (𝟙 (Spec (CommRingCat.of M))), αiso⟩).iso ≪≫
          eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hsnd_eq αiso))⟩ :
        CategoryTheory.Limits.CategoricalPullback (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor
          (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor) =
      ⟨schemePt (Spec.map (CommRingCat.ofHom φM)),
        schemePt (Spec.map (CommRingCat.ofHom φM)),
        eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (hfst_eq (Iso.refl _)).symm) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
            (Spec.map (CommRingCat.ofHom φM)).op).obj
            ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
              schemePt (𝟙 (Spec (CommRingCat.of M))), Iso.refl _⟩).iso ≪≫
          eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hsnd_eq (Iso.refl _)))⟩ := by
    congr 1
    apply Iso.ext
    have hmapIso : ∀ ιiso : (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
          (schemePt (𝟙 (Spec (CommRingCat.of M)))) ≅
          (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor.obj
          (schemePt (𝟙 (Spec (CommRingCat.of M)))),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
          (Spec.map (CommRingCat.ofHom φM)).op).obj
          ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
            schemePt (𝟙 (Spec (CommRingCat.of M))), ιiso⟩).iso.hom =
        ((Cat.Hom.toNatIso (aMap.naturality
          (Spec.map (CommRingCat.ofHom φM)).op.toLoc)).app
            (schemePt (𝟙 (Spec (CommRingCat.of M))))).hom ≫
          (W.W.toStack.toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom φM)).op.toLoc).toFunctor.map ιiso.hom ≫
          ((Cat.Hom.toNatIso (aMap.naturality
            (Spec.map (CommRingCat.ofHom φM)).op.toLoc)).app
            (schemePt (𝟙 (Spec (CommRingCat.of M))))).inv := by
      intro ιiso
      rfl
    simp only [Iso.trans_hom, hmapIso, hmapα', Iso.refl_hom,
      CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id,
      CategoryTheory.Category.assoc, Iso.hom_inv_id_assoc]
    exact Eq.refl _
  have keyα : Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y_α =
      Rdiag.pointOf ⟨schemePt (Spec.map (CommRingCat.ofHom φM)),
        schemePt (Spec.map (CommRingCat.ofHom φM)),
        eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (hfst_eq αiso).symm) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
            (Spec.map (CommRingCat.ofHom φM)).op).obj
            ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
              schemePt (𝟙 (Spec (CommRingCat.of M))), αiso⟩).iso ≪≫
          eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hsnd_eq αiso))⟩ := by
    rw [← Rdiag.pointOf_objOf (Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y_α)]
    exact (Rdiag.pointOf_eq_iff).mpr (hobjOf_restrict αiso y_α εα)
  have key1 : Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y1 =
      Rdiag.pointOf ⟨schemePt (Spec.map (CommRingCat.ofHom φM)),
        schemePt (Spec.map (CommRingCat.ofHom φM)),
        eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (hfst_eq (Iso.refl _)).symm) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aMap aMap
            (Spec.map (CommRingCat.ofHom φM)).op).obj
            ⟨schemePt (𝟙 (Spec (CommRingCat.of M))),
              schemePt (𝟙 (Spec (CommRingCat.of M))), Iso.refl _⟩).iso ≪≫
          eqToIso (congrArg (aMap.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (hsnd_eq (Iso.refl _)))⟩ := by
    rw [← Rdiag.pointOf_objOf (Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y1)]
    exact (Rdiag.pointOf_eq_iff).mpr (hobjOf_restrict (Iso.refl _) y1 ε1)
  have hyΩ : Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y_α =
      Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op y1 :=
    keyα.trans ((congrArg Rdiag.pointOf hc'_eq).trans key1.symm)
  have hιinj : Function.Injective ((CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app
      (op (Spec (CommRingCat.of Ω)))) := by
    haveI : CategoryTheory.Mono ((CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app
        (op (Spec (CommRingCat.of Ω)))) :=
      inferInstanceAs (CategoryTheory.Mono
        (((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op (Spec (CommRingCat.of Ω)))).map
          (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase)))
    exact CategoryTheory.injective_of_mono _
  have hιnat : ∀ z : Rdiag.isomSpace.obj (op (Spec (CommRingCat.of M))),
      (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app (op (Spec (CommRingCat.of Ω)))
        (Rdiag.isomSpace.map (Spec.map (CommRingCat.ofHom φM)).op z) =
      Rdiag.space.map (Spec.map (CommRingCat.ofHom φM)).op
        ((CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app _ z) :=
    fun z => by
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (CategoryTheory.NatTrans.naturality
          (CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase)
          (Spec.map (CommRingCat.ofHom φM)).op) z
      exact h
  have hzαΩeq : Rdiag.isomSpace.map (Spec.map (CommRingCat.ofHom φM)).op z_α =
      Rdiag.isomSpace.map (Spec.map (CommRingCat.ofHom φM)).op z1 :=
    hιinj (by rw [hιnat, hιnat, hιzα, hιz1, hyΩ])
  have hinvα : eI'.inv.app _ z_α = σ_α :=
    (congrArg (eI'.inv.app _) hσ_α_eq).symm.trans
      (ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app eI'.hom_inv_id (op (Spec (CommRingCat.of M)))) σ_α)
  have hinv1 : eI'.inv.app _ z1 = σ1 :=
    (congrArg (eI'.inv.app _) hσ1_eq).symm.trans
      (ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app eI'.hom_inv_id (op (Spec (CommRingCat.of M)))) σ1)
  have hσeq : Spec.map (CommRingCat.ofHom φM) ≫ σ_α =
      Spec.map (CommRingCat.ofHom φM) ≫ σ1 := by
    have e1 : eI'.inv.app (op (Spec (CommRingCat.of Ω)))
        (Rdiag.isomSpace.map (Spec.map (CommRingCat.ofHom φM)).op z_α) =
        Spec.map (CommRingCat.ofHom φM) ≫ σ_α := by
      rw [NatTrans.naturality_apply, hinvα]
      simp
    have e2 : eI'.inv.app (op (Spec (CommRingCat.of Ω)))
        (Rdiag.isomSpace.map (Spec.map (CommRingCat.ofHom φM)).op z1) =
        Spec.map (CommRingCat.ofHom φM) ≫ σ1 := by
      rw [NatTrans.naturality_apply, hinv1]
      simp
    rw [hzαΩeq] at e1
    exact e1.symm.trans e2
  -- Points of the finite scheme `I'` inject under the field extension `φM`.
  have hΓ : ∀ t : M, (Spec.map (CommRingCat.ofHom φM)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of M)).inv t) =
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv (φM t) := by
    intro t
    have h := congrArg (fun f : (CommRingCat.of M) ⟶ Γ(Spec (CommRingCat.of Ω), ⊤) => f.hom t)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φM))
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    exact h.symm
  have hinjΓ : Function.Injective (Spec.map (CommRingCat.ofHom φM)).appTop.hom := by
    intro a₁ a₂ hab
    have e1 : a₁ = (Scheme.ΓSpecIso (CommRingCat.of M)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₁) :=
      ((Scheme.ΓSpecIso (CommRingCat.of M)).hom_inv_id_apply a₁).symm
    have e2 : a₂ = (Scheme.ΓSpecIso (CommRingCat.of M)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₂) :=
      ((Scheme.ΓSpecIso (CommRingCat.of M)).hom_inv_id_apply a₂).symm
    rw [e1, e2, hΓ, hΓ] at hab
    have h2 : φM ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₁) =
        φM ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₂) := by
      have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom hab
      simpa using h3
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of M)).hom a₁ =
        (Scheme.ΓSpecIso (CommRingCat.of M)).hom a₂ := φM.injective h2
    calc a₁ = (Scheme.ΓSpecIso (CommRingCat.of M)).inv
          ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₁) := e1
      _ = (Scheme.ΓSpecIso (CommRingCat.of M)).inv
          ((Scheme.ΓSpecIso (CommRingCat.of M)).hom a₂) := by rw [h4]
      _ = a₂ := (Scheme.ΓSpecIso (CommRingCat.of M)).hom_inv_id_apply a₂
  have hσinj : ∀ σ₁ σ₂ : Spec (CommRingCat.of M) ⟶ I',
      Spec.map (CommRingCat.ofHom φM) ≫ σ₁ =
        Spec.map (CommRingCat.ofHom φM) ≫ σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ h
    apply ext_of_isAffine
    have happ : (Spec.map (CommRingCat.ofHom φM) ≫ σ₂).appTop =
        (Spec.map (CommRingCat.ofHom φM) ≫ σ₁).appTop := congrArg Scheme.Hom.appTop h.symm
    have hcomp : ∀ (f : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of M))
        (g : Spec (CommRingCat.of M) ⟶ I'), (f ≫ g).appTop = g.appTop ≫ f.appTop :=
      fun f g => rfl
    rw [hcomp, hcomp] at happ
    ext s
    have happ2 := ConcreteCategory.congr_hom happ s
    simp only [CommRingCat.comp_apply] at happ2
    exact (hinjΓ happ2).symm
  have hσ : σ_α = σ1 := hσinj _ _ hσeq
  have hz : z_α = z1 := by
    have h1 : eI'.hom.app _ σ_α = eI'.hom.app _ σ1 := by rw [hσ]
    rwa [hσ_α_eq, hσ1_eq] at h1
  have hy : y_α = y1 := by
    have h1 := congrArg ((CategoryTheory.Limits.equalizer.ι Rdiag.toSource Rdiag.toBase).app
      (op (Spec (CommRingCat.of M)))) hz
    rwa [hιzα, hιz1] at h1
  haveI : IsDiscrete ((schemeStack (Spec (CommRingCat.of M))).toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of M))⟩) :=
    inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (Spec (CommRingCat.of M)))).obj ⟨op (Spec (CommRingCat.of M))⟩))
  set u : (⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))),
        αiso⟩ : CategoryTheory.Limits.CategoricalPullback (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor
        (aMap.app ⟨op (Spec (CommRingCat.of M))⟩).toFunctor) ≅
      ⟨schemePt (𝟙 (Spec (CommRingCat.of M))), schemePt (𝟙 (Spec (CommRingCat.of M))),
        Iso.refl _⟩ :=
    εα.symm ≪≫ eqToIso (congrArg Rdiag.objOf hy) ≪≫ ε1 with hudef
  have hαiso_id : αiso.hom = 𝟙 _ := by
    have hw := u.hom.w
    have hf1 : u.hom.fst = 𝟙 _ := Subsingleton.elim _ _
    have hf2 : u.hom.snd = 𝟙 _ := Subsingleton.elim _ _
    simp only [hf1, hf2, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Iso.refl_hom] at hw
    exact hw.symm
  have hαfst : α.fst = 𝟙 x.fst := by
    have hII : eqToHom hId.symm ≫ eqToHom hId = 𝟙 _ :=
      (CategoryTheory.eqToHom_trans _ _).trans (CategoryTheory.eqToHom_refl _ _)
    have hconj : α.fst =
        Φiso.inv ≫ eqToHom hId.symm ≫ αiso.hom ≫ eqToHom hId ≫ Φiso.hom := by
      rw [hαiso_hom]
      have stepA : α.fst =
          Φiso.inv ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom :=
        ((CategoryTheory.Category.id_comp _).symm.trans
          (congrArg (· ≫ α.fst) (Iso.inv_hom_id Φiso).symm)).trans
        ((CategoryTheory.Category.assoc _ _ _).trans
        ((congrArg (Φiso.inv ≫ Φiso.hom ≫ ·)
            (CategoryTheory.Category.comp_id _).symm).trans
        (congrArg (fun f => Φiso.inv ≫ Φiso.hom ≫ α.fst ≫ f)
          (Iso.inv_hom_id Φiso).symm)))
      have stepB : Φiso.inv ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom =
          Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
            Φiso.inv ≫ eqToHom hId.symm) ≫ eqToHom hId ≫ Φiso.hom := by
        calc Φiso.inv ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom
            = (Φiso.inv ≫ 𝟙 _) ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom :=
              congrArg (· ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom)
                (CategoryTheory.Category.comp_id Φiso.inv).symm
          _ = Φiso.inv ≫ 𝟙 _ ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom :=
              CategoryTheory.Category.assoc _ _ _
          _ = Φiso.inv ≫ (eqToHom hId.symm ≫ eqToHom hId) ≫
              (Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ Φiso.hom) :=
              congrArg (fun f => Φiso.inv ≫ f ≫ Φiso.hom ≫ α.fst ≫
                Φiso.inv ≫ Φiso.hom) hII.symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              Φiso.inv ≫ Φiso.hom) :=
              congrArg (Φiso.inv ≫ ·) (CategoryTheory.Category.assoc _ _ _)
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              (Φiso.inv ≫ 𝟙 _) ≫ Φiso.hom) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫
                Φiso.hom ≫ α.fst ≫ f ≫ Φiso.hom))
                (CategoryTheory.Category.comp_id Φiso.inv).symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              Φiso.inv ≫ 𝟙 _ ≫ Φiso.hom) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫
                Φiso.hom ≫ α.fst ≫ f)) (CategoryTheory.Category.assoc _ _ _)
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              Φiso.inv ≫ (eqToHom hId.symm ≫ eqToHom hId) ≫ Φiso.hom) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫
                Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ f ≫ Φiso.hom)) hII.symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              Φiso.inv ≫ (eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom))) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫
                Φiso.hom ≫ α.fst ≫ Φiso.inv ≫ f))
                (CategoryTheory.Category.assoc _ _ _)
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫ α.fst ≫
              (Φiso.inv ≫ eqToHom hId.symm) ≫ (eqToHom hId ≫ Φiso.hom)) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫
                Φiso.hom ≫ α.fst ≫ f))
                (CategoryTheory.Category.assoc _ _ _).symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫ (eqToHom hId ≫ Φiso.hom ≫
              (α.fst ≫ (Φiso.inv ≫ eqToHom hId.symm)) ≫
              (eqToHom hId ≫ Φiso.hom)) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫
                (eqToHom hId ≫ Φiso.hom ≫ f))
                (CategoryTheory.Category.assoc _ _ _).symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫
              ((eqToHom hId ≫ Φiso.hom) ≫
                ((α.fst ≫ (Φiso.inv ≫ eqToHom hId.symm)) ≫
                  (eqToHom hId ≫ Φiso.hom))) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ f)
                (CategoryTheory.Category.assoc _ _ _).symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫
              (((eqToHom hId ≫ Φiso.hom) ≫
                (α.fst ≫ (Φiso.inv ≫ eqToHom hId.symm))) ≫
                (eqToHom hId ≫ Φiso.hom)) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ f)
                (CategoryTheory.Category.assoc _ _ _).symm
          _ = Φiso.inv ≫ eqToHom hId.symm ≫
              ((eqToHom hId ≫ Φiso.hom ≫ α.fst ≫ Φiso.inv ≫
                eqToHom hId.symm) ≫ (eqToHom hId ≫ Φiso.hom)) :=
              congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ f)
                (congrArg (· ≫ (eqToHom hId ≫ Φiso.hom))
                  (CategoryTheory.Category.assoc _ _ _))
      exact stepA.trans stepB
    rw [hconj, hαiso_id]
    calc Φiso.inv ≫ eqToHom hId.symm ≫ 𝟙 _ ≫ eqToHom hId ≫ Φiso.hom
        = Φiso.inv ≫ eqToHom hId.symm ≫ eqToHom hId ≫ Φiso.hom :=
          congrArg (fun f => Φiso.inv ≫ eqToHom hId.symm ≫ f)
            (CategoryTheory.Category.id_comp _)
      _ = Φiso.inv ≫ (eqToHom hId.symm ≫ eqToHom hId) ≫ Φiso.hom :=
          congrArg (Φiso.inv ≫ ·) (CategoryTheory.Category.assoc _ _ _).symm
      _ = Φiso.inv ≫ 𝟙 _ ≫ Φiso.hom :=
          congrArg (fun f => Φiso.inv ≫ f ≫ Φiso.hom) hII
      _ = Φiso.inv ≫ Φiso.hom :=
          congrArg (Φiso.inv ≫ ·) (CategoryTheory.Category.id_comp _)
      _ = 𝟙 _ := Iso.inv_hom_id Φiso
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · exact hαfst
  · exact hαsnd

end HodgeAtoms.Stack
