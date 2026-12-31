module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.Scheme.Normal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic-point evaluation through a map induced by a scheme automorphism identifies
the stack and scheme function fields. -/
@[blueprint "normalSchemeStack_genericPointData_fieldIso"]
theorem normalSchemeStack_genericPointData_fieldIso {B : Scheme.{u}}
    (S : Scheme.{u}) [S.Over B] [IsIntegral S]
    (p : StackInGroupoids.Hom (schemeStack S)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X)
    {e : S ⟶ S} [IsIso e]
    (hp : p = schemeStackMap e)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X)
    (hξSpec : ∀ z : Spec S.functionField,
      StackPoints.ofObj
        ((p.app (.mk (op (Spec S.functionField)))).toFunctor.obj
          (show (schemeStack S).toSchPseudofunctor.obj (.mk (op (Spec S.functionField))) from
            ⟨⟨S.fromSpecStalk (genericPoint S)⟩⟩)) z = ξ) :
    ∃ b : functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X ξ ≃+*
      S.functionField,
      b.toRingHom = genericPointEvaluation
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X
        ξ S p hξSpec := by
  classical
  subst hp
  let X := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X
  let p : StackInGroupoids.Hom (schemeStack S) X := schemeStackMap e
  have he : e (genericPoint S) = genericPoint S := genericPoint_eq_of_isOpenImmersion e
  have hei : (inv e) (genericPoint S) = genericPoint S := genericPoint_eq_of_isOpenImmersion (inv e)
  -- Helper 1: For any `f : T ⟶ S` and `t : T`, `StackPoints.ofObj ⟨⟨f⟩⟩ t = StackPoints.ofScheme id (f t)`.
  have hofObj : ∀ {T : Scheme.{u}} (x : (schemeStack S).toSchPseudofunctor.obj (.mk (op T))) (t : T),
      StackPoints.ofObj (X := schemeStack S) x t =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
          ((show T ⟶ S from pt (yoneda.obj S) x) t) := by
    intro T x t
    let f : T ⟶ S := pt (yoneda.obj S) x
    apply Quot.sound
    let L : Scheme.{u} := Spec (T.residueField t)
    have hL : IsSpecOfField L := ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let j : L ⟶ Spec (S.residueField (f t)) := Spec.map (f.residueFieldMap t)
    refine ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
    have hcomm : j ≫ S.fromSpecResidueField (f t) = T.fromSpecResidueField t ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f t
    have heq : pt (yoneda.obj S)
        (((schemeStack S).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          (((schemeStack S).toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x)) =
        pt (yoneda.obj S)
          (((schemeStack S).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            (((schemeStack S).toSchPseudofunctor.map
              (S.fromSpecResidueField (f t)).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor).app
                (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩))) := by
      change 𝟙 L ≫ T.fromSpecResidueField t ≫ f = j ≫ S.fromSpecResidueField (f t) ≫ 𝟙 S
      simpa [Category.assoc] using hcomm.symm
    have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj (.mk (op L))}
        (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
    exact ⟨homOfEq (yoneda.obj S) heq, homOfEq (yoneda.obj S) heq.symm, hsub _ _, hsub _ _⟩
  -- Helper 2: `ξ = StackPoints.ofScheme id (genericPoint S)`.
  have hξ_eq : ξ = StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) (genericPoint S) := by
    have hz := hξSpec (IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S)))
    rw [← hz]
    exact (hofObj _ _).trans (congrArg _ (by
      change e (S.fromSpecStalk (genericPoint S)
          (IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S)))) = genericPoint S
      rw [S.fromSpecStalk_closedPoint, he]))
  -- Helper 3: Every `x : (schemeStack S)(T)` mapping into `ξ` has `(pt x) t = genericPoint S`.
  have hpoint : ∀ {T : Scheme.{u}} (x : (schemeStack S).toSchPseudofunctor.obj (.mk (op T))),
      (∀ t : T, StackPoints.ofObj (X := schemeStack S) x t = ξ) →
      ∀ t : T, (show T ⟶ S from pt (yoneda.obj S) x) t = genericPoint S := by
    intro T x hx t
    have h1 := hx t
    rw [hofObj, hξ_eq] at h1
    exact (isHomeomorph_stackPointsOfScheme_id S).injective h1
  -- Helper 4: Unique factorization through `S.fromSpecStalk (genericPoint S)`.
  have hfactor : ∀ {T : Scheme.{u}} (f : T ⟶ S),
      (∀ t : T, f t = genericPoint S) →
      ∃! g : T ⟶ Spec S.functionField, g ≫ S.fromSpecStalk (genericPoint S) = f := by
    intro T f hf
    let U : S.Opens := (S.affineCover.f (S.affineCover.idx (genericPoint S))).opensRange
    have hU : IsAffineOpen U := isAffineOpen_opensRange (S.affineCover.f _)
    have hgenU : genericPoint S ∈ U := S.affineCover.covers (genericPoint S)
    have : Nonempty U := ⟨⟨genericPoint S, hgenU⟩⟩
    have : IsFractionRing Γ(S, U) S.functionField :=
      functionField_isFractionRing_of_isAffineOpen S U hU
    have hfs : S.fromSpecStalk (genericPoint S) =
        Spec.map (S.presheaf.germ U (genericPoint S) hgenU) ≫ hU.fromSpec :=
      (hU.fromSpecStalk_eq_fromSpecStalk hgenU).symm
    have hrange_f : Set.range f ⊆ (U : Set S) := by
      rintro _ ⟨t, rfl⟩
      rw [hf t]
      exact hgenU
    let fU : T ⟶ Spec Γ(S, U) := IsOpenImmersion.lift hU.fromSpec f (by
      rw [hU.range_fromSpec]
      exact hrange_f)
    have hfU : fU ≫ hU.fromSpec = f := IsOpenImmersion.lift_fac _ _ _
    let φ : Γ(S, U) ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso Γ(S, U)).inv ≫ fU.appTop
    have hφ_unit : ∀ r : nonZeroDivisors Γ(S, U), IsUnit (φ.hom r.1) := by
      intro r
      have htop : T.basicOpen (φ.hom r.1) = ⊤ := by
        apply top_le_iff.mp
        intro t _
        rw [Scheme.mem_basicOpen T (φ.hom r.1) t trivial]
        have hfUt : fU t = genericPoint (Spec Γ(S, U)) := by
          apply hU.fromSpec.isOpenEmbedding.injective
          have h1 : hU.fromSpec (fU t) = genericPoint S := by
            rw [← Scheme.Hom.comp_apply, hfU, hf t]
          have h2 : hU.fromSpec (genericPoint (Spec Γ(S, U))) = genericPoint S :=
            genericPoint_eq_of_isOpenImmersion hU.fromSpec
          exact h1.trans h2.symm
        have hr_notMem : r.1 ∉ (fU t).asIdeal := by
          rw [hfUt, genericPoint_eq_bot_of_affine]
          intro hmem
          exact nonZeroDivisors.ne_zero r.2 (Ideal.mem_bot.mp hmem)
        have hgerm_eq : T.presheaf.germ ⊤ t trivial (φ.hom r.1) =
            (fU.stalkMap t).hom
              ((Spec Γ(S, U)).presheaf.germ ⊤ (fU t) trivial
                ((Scheme.ΓSpecIso Γ(S, U)).inv.hom r.1)) := by
          have h := congrArg (fun m => m ((Scheme.ΓSpecIso Γ(S, U)).inv r.1))
            (Scheme.Hom.germ_stalkMap fU ⊤ t trivial)
          exact h.symm
        rw [hgerm_eq]
        apply RingHom.isUnit_map
        have hmem_open : fU t ∈ (Spec Γ(S, U)).basicOpen ((Scheme.ΓSpecIso Γ(S, U)).inv.hom r.1) := by
          rw [basicOpen_eq_of_affine]
          exact hr_notMem
        exact (Scheme.mem_basicOpen (Spec Γ(S, U)) ((Scheme.ΓSpecIso Γ(S, U)).inv.hom r.1)
          (fU t) trivial).mp hmem_open
      have hu : IsUnit (T.presheaf.map (homOfLE (T.basicOpen_le (φ.hom r.1))).op (φ.hom r.1)) :=
        T.toRingedSpace.isUnit_res_basicOpen (φ.hom r.1)
      have hmap : T.presheaf.map (homOfLE (T.basicOpen_le (φ.hom r.1))).op =
          T.presheaf.map (eqToHom htop).op := by
        congr 1
      rw [hmap] at hu
      let e := (asIso (T.presheaf.map (eqToHom htop).op)).commRingCatIsoToRingEquiv
      exact (MulEquiv.isUnit_map e.toMulEquiv).mp hu
    let ψ : S.functionField →+* Γ(T, ⊤) :=
      IsLocalization.lift (M := nonZeroDivisors Γ(S, U)) (S := S.functionField) (g := φ.hom) hφ_unit
    have hψ_comp : S.presheaf.germ U (genericPoint S) hgenU ≫ CommRingCat.ofHom ψ = φ := by
      ext x
      exact IsLocalization.lift_eq (M := nonZeroDivisors Γ(S, U)) (S := S.functionField)
        (g := φ.hom) hφ_unit x
    let g : T ⟶ Spec S.functionField :=
      (ΓSpec.adjunction.homEquiv T (op S.functionField)) (CommRingCat.ofHom ψ).op
    have hg_app : (Scheme.ΓSpecIso S.functionField).inv ≫ g.appTop = CommRingCat.ofHom ψ :=
      ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom ψ)
    have hsymm : ∀ {R : CommRingCat.{u}} (h : T ⟶ Spec R),
        ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop =
          (Scheme.ΓSpecIso R).inv ≫ h.appTop := by
      intro R h
      have h' := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := T) (B := R)
        ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop
      have heq : (ΓSpec.adjunction.homEquiv T (op R))
          ((ΓSpec.adjunction.homEquiv T (op R)).symm h).unop.op = h :=
        Equiv.apply_symm_apply _ h
      exact h'.symm.trans (congrArg (fun k => (Scheme.ΓSpecIso R).inv ≫ k.appTop) heq)
    have hSpec_inj : ∀ {R : CommRingCat.{u}} {a b : T ⟶ Spec R},
        (Scheme.ΓSpecIso R).inv ≫ a.appTop = (Scheme.ΓSpecIso R).inv ≫ b.appTop → a = b := by
      intro R a b hab
      apply (ΓSpec.adjunction.homEquiv T (op R)).symm.injective
      apply Quiver.Hom.unop_inj
      rw [hsymm a, hsymm b, hab]
    have hnat_germ : (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec.map (S.presheaf.germ U (genericPoint S) hgenU)).appTop =
        S.presheaf.germ U (genericPoint S) hgenU ≫ (Scheme.ΓSpecIso S.functionField).inv :=
      (Scheme.ΓSpecIso_inv_naturality (S.presheaf.germ U (genericPoint S) hgenU)).symm
    have hg_spec : g ≫ Spec.map (S.presheaf.germ U (genericPoint S) hgenU) = fU := by
      apply hSpec_inj
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, hnat_germ, Category.assoc, hg_app]
      exact hψ_comp
    refine ⟨g, ?_, ?_⟩
    · show g ≫ S.fromSpecStalk (genericPoint S) = f
      rw [hfs, ← Category.assoc, hg_spec, hfU]
    · intro g' hg'
      have hg'_spec : g' ≫ Spec.map (S.presheaf.germ U (genericPoint S) hgenU) = fU := by
        apply (cancel_mono hU.fromSpec).mp
        rw [Category.assoc, ← hfs, hg', hfU]
      apply hSpec_inj
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(S, U))
      ext x
      have h1 : S.presheaf.germ U (genericPoint S) hgenU ≫
          (Scheme.ΓSpecIso S.functionField).inv ≫ g'.appTop =
          S.presheaf.germ U (genericPoint S) hgenU ≫
          (Scheme.ΓSpecIso S.functionField).inv ≫ g.appTop := by
        rw [← Category.assoc, ← hnat_germ, Category.assoc, ← Scheme.Hom.comp_appTop, hg'_spec,
          ← hg_spec, Scheme.Hom.comp_appTop, ← Category.assoc, hnat_germ, Category.assoc]
      exact congrArg (fun m => m x) h1
  have hfactor_e : ∀ {T : Scheme.{u}} (f : T ⟶ S),
      (∀ t : T, f t = genericPoint S) →
      ∃! g : T ⟶ Spec S.functionField, g ≫ S.fromSpecStalk (genericPoint S) ≫ e = f := by
    intro T f hf
    obtain ⟨g, hg, huniq⟩ := hfactor (f ≫ inv e) (fun t => by
      rw [Scheme.Hom.comp_apply, hf t, hei])
    refine ⟨g, ?_, fun g' hg' => huniq g' ?_⟩
    · change g ≫ S.fromSpecStalk (genericPoint S) ≫ e = f
      simpa [Category.assoc] using congrArg (· ≫ e) hg
    · change g' ≫ S.fromSpecStalk (genericPoint S) = f ≫ inv e
      change g' ≫ S.fromSpecStalk (genericPoint S) ≫ e = f at hg'
      simpa [Category.assoc] using congrArg (· ≫ inv e) hg'
  -- Helper 5: Show `genericPointEvaluation` is bijective and build `RingEquiv`.
  let ev : functionField X ξ →+* S.functionField := genericPointEvaluation X ξ S p hξSpec
  have hbij : Function.Bijective ev := by
    let a₀ : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
      ⟨⟨Spec S.functionField,
        (p.app (.mk (op (Spec S.functionField)))).toFunctor.obj ⟨⟨S.fromSpecStalk (genericPoint S)⟩⟩⟩,
        inferInstance, hξSpec⟩
    have ha₀_pt : pt (yoneda.obj S) a₀.1.2 = S.fromSpecStalk (genericPoint S) ≫ e := rfl
    have hfactor_a : ∀ a : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ},
        ∃! g : a.1.1 ⟶ Spec S.functionField,
          g ≫ S.fromSpecStalk (genericPoint S) ≫ e = pt (yoneda.obj S) a.1.2 :=
      fun a => hfactor_e (pt (yoneda.obj S) a.1.2) (hpoint a.1.2 a.2.2)
    have hiso_of_eq : ∀ {T : Scheme.{u}}
        {x y : (schemeStack S).toSchPseudofunctor.obj (.mk (op T))},
        pt (yoneda.obj S) x = pt (yoneda.obj S) y → Nonempty (x ≅ y) := by
      intro T x y h
      have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj (.mk (op T))}
          (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
      exact ⟨⟨homOfEq (yoneda.obj S) h, homOfEq (yoneda.obj S) h.symm, hsub _ _, hsub _ _⟩⟩
    constructor
    · -- Injectivity
      intro s₁ s₂ heq
      have ha₀_eq : s₁.1 a₀ = s₂.1 a₀ := by
        have h1 := genericPointEvaluation_apply ξ S p hξSpec s₁
        have h2 := genericPointEvaluation_apply ξ S p hξSpec s₂
        have h3 : (Scheme.ΓSpecIso S.functionField).hom (s₁.1 a₀) =
            (Scheme.ΓSpecIso S.functionField).hom (s₂.1 a₀) := by
          rw [← h1, ← h2]
          exact heq
        exact (Scheme.ΓSpecIso S.functionField).commRingCatIsoToRingEquiv.injective h3
      apply Subtype.ext
      funext a
      obtain ⟨g, hg, -⟩ := hfactor_a a
      have hiso : Nonempty (a.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a₀.1.2) := by
        apply hiso_of_eq
        exact hg.symm.trans (congrArg (g ≫ ·) ha₀_pt.symm)
      rw [s₁.2 a₀ a g hiso, s₂.2 a₀ a g hiso, ha₀_eq]
    · -- Surjectivity
      intro c
      let cTop : Γ(Spec S.functionField, ⊤) := (Scheme.ΓSpecIso S.functionField).inv c
      let sfun : ∀ a : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
          IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, Γ(a.1.1, ⊤) :=
        fun a => (hfactor_a a).choose.appTop cTop
      have hs_mem : sfun ∈ functionField X ξ := by
        intro a b h ⟨e⟩
        have hga := (hfactor_a a).choose_spec.1
        have hgb_uniq := (hfactor_a b).choose_spec.2
        have hpt_b : pt (yoneda.obj S) b.1.2 = h ≫ pt (yoneda.obj S) a.1.2 :=
          hom_eq (yoneda.obj S) e.hom
        have hcomp_eq : h ≫ (hfactor_a a).choose = (hfactor_a b).choose := by
          apply hgb_uniq
          rw [Category.assoc, hga, hpt_b]
        change (hfactor_a b).choose.appTop cTop = h.appTop ((hfactor_a a).choose.appTop cTop)
        rw [← hcomp_eq, Scheme.Hom.comp_appTop]
        rfl
      refine ⟨⟨sfun, hs_mem⟩, ?_⟩
      rw [show ev ⟨sfun, hs_mem⟩ = (Scheme.ΓSpecIso S.functionField).hom (sfun a₀) from
        genericPointEvaluation_apply ξ S p hξSpec ⟨sfun, hs_mem⟩]
      have hga₀ : (hfactor_a a₀).choose = 𝟙 (Spec S.functionField) := by
        symm
        apply (hfactor_a a₀).choose_spec.2
        rw [Category.id_comp, ha₀_pt]
      dsimp only [sfun]
      rw [hga₀]
      simp [cTop]
  exact ⟨RingEquiv.ofBijective ev hbij, rfl⟩

end HodgeAtoms.Stack
