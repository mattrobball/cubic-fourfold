module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_cover_general

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two strong transformations from the stack of a coproduct of schemes (for an arbitrary
index type, the coproduct being assumed to exist in `Scheme.{u}`) into a stack in
groupoids are isomorphic with prescribed restrictions along the coproduct inclusions,
whenever the restrictions are isomorphic by the prescribed isomorphisms. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_iso_general"]
theorem coproduct_strongTrans_iso_ofComponents_general {X : StackInGroupoids.{u}}
    {K : Type*} (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (η₁ η₂ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (h : ∀ k, @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (A k)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      ((schemeStackMap (Limits.Sigma.ι A k) ≫ η₁) :
        (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      ((schemeStackMap (Limits.Sigma.ι A k) ≫ η₂) :
        (schemeStack (A k)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)) :
    ∃ m : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (∐ A)).toSchPseudofunctor) (G := X.toSchPseudofunctor)) η₁ η₂,
      ∀ k, Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap (Limits.Sigma.ι A k)) m.hom =
        (h k).hom := by
  classical
  -- A separating map to a binary coproduct: the `k`-th summand goes to the left copy,
  -- every other summand to the right copy of the whole coproduct.
  have hψ : ∀ k, ∃ ψ : (∐ A) ⟶ ∐ (fun b : Bool => if b then ∐ A else A k),
      Limits.Sigma.ι A k ≫ ψ = Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) false ∧
      ∀ j, j ≠ k → Limits.Sigma.ι A j ≫ ψ =
        Limits.Sigma.ι A j ≫ Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) true := by
    intro k
    refine ⟨Limits.Sigma.desc (fun j =>
      if h : j = k then h.symm ▸ Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) false
      else Limits.Sigma.ι A j ≫
        Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) true), ?_, ?_⟩
    · rw [Limits.Sigma.ι_comp_desc]
      simp
    · intro j hj
      rw [Limits.Sigma.ι_comp_desc]
      simp [hj]
  -- Coproduct inclusions are monomorphisms, via the separating map and monicity of the
  -- left inclusion of the binary coproduct.
  have hmono : ∀ k, Mono (Limits.Sigma.ι A k) := by
    intro k
    obtain ⟨ψ, hψk, -⟩ := hψ k
    have hmonoB : Mono (Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) false) := by
      have hoi : IsOpenImmersion
          (Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A k) false) := by
        rw [← AlgebraicGeometry.sigmaOpenCover_f (fun b : Bool => if b then ∐ A else A k) false]
        exact (AlgebraicGeometry.sigmaOpenCover _).map_prop false
      infer_instance
    constructor
    intro Z f g hfg
    apply hmonoB.right_cancellation
    rw [← hψk, ← Category.assoc, ← Category.assoc, hfg]
  -- Over an empty scheme, morphisms in a fibre of `X` are unique.
  have hsub : ∀ {Y : Scheme.{u}} (hY : IsEmpty Y) (a b : X.toSchPseudofunctor.obj ⟨op Y⟩),
      Subsingleton (a ⟶ b) := by
    intro Y hY a b
    set E : Empty → Scheme.{u} := fun i => Empty.elim i with hE
    have hcov : Sieve.ofArrows E (fun i : Empty => Empty.elim i) ∈ Scheme.fppfTopology Y := by
      show Sieve.generate (Presieve.ofArrows E (fun i : Empty => Empty.elim i)) ∈ _
      rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
      exact Scheme.bot_mem_grothendieckTopology (P := @Flat ⊓ @LocallyOfFinitePresentation) Y
    have heq := Pseudofunctor.isEquivalence_toDescentData
      (F := X.toSchPseudofunctor) (f := fun i : Empty => Empty.elim i) hcov
    set T := X.toSchPseudofunctor.toDescentData (fun i : Empty => Empty.elim i) with hT
    have hsub' : Subsingleton (T.obj a ⟶ T.obj b) :=
      ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i => Empty.elim i)⟩
    exact ⟨fun φ ψ => heq.faithful.map_injective (hsub'.elim (T.map φ) (T.map ψ))⟩
  -- A scheme mapping to two distinct summands over the coproduct is empty.
  have hempty : ∀ {Y : Scheme.{u}} {i j : K} (hij : i ≠ j) {a : Y ⟶ A i} {b : Y ⟶ A j},
      a ≫ Limits.Sigma.ι A i = b ≫ Limits.Sigma.ι A j → IsEmpty Y := by
    intro Y i j hij a b hab
    obtain ⟨ψ, hψi, hψj⟩ := hψ i
    refine ⟨fun y => ?_⟩
    have hpt : ψ.base ((Limits.Sigma.ι A i).base (a.base y)) =
        ψ.base ((Limits.Sigma.ι A j).base (b.base y)) :=
      congrArg (fun p => ψ.base p) (congrArg (fun f : Y ⟶ ∐ A => f.base y) hab)
    have hleft : ψ.base ((Limits.Sigma.ι A i).base (a.base y)) =
        (Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A i) false).base (a.base y) := by
      have h := congrArg (fun f : A i ⟶ ∐ (fun b : Bool => if b then ∐ A else A i) =>
        f.base (a.base y)) hψi
      exact h
    have hright : ψ.base ((Limits.Sigma.ι A j).base (b.base y)) =
        (Limits.Sigma.ι (fun b : Bool => if b then ∐ A else A i) true).base
          ((Limits.Sigma.ι A j).base (b.base y)) := by
      have h := congrArg (fun f : A j ⟶ ∐ (fun b : Bool => if b then ∐ A else A i) =>
        f.base (b.base y)) (hψj j (Ne.symm hij))
      exact h
    have heq := hleft.symm.trans (hpt.trans hright)
    have hmk := (AlgebraicGeometry.sigmaι_eq_iff (fun b : Bool => if b then ∐ A else A i)
      false true (a.base y) ((Limits.Sigma.ι A j).base (b.base y))).1 heq
    exact (show (false : Bool) ≠ true by decide) (congrArg Sigma.fst hmk)
  -- Evaluate both transformations at the identity of the coproduct (2-Yoneda).
  set x₁ := (StackInGroupoids.yonedaEquiv (∐ A) X).functor.obj η₁ with hx₁
  set x₂ := (StackInGroupoids.yonedaEquiv (∐ A) X).functor.obj η₂ with hx₂
  -- Evaluation of a restricted transformation is the pullback of the evaluation, by the
  -- canonical isomorphism from naturality of the transformation along the inclusion.
  set e₁ : ∀ k, (StackInGroupoids.yonedaEquiv (A k) X).functor.obj
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A k)) η₁) ≅
      (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj x₁ :=
    fun k => eqToIso (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj (by
      have halpha : ((schemeStackMap (Limits.Sigma.ι A k)).app (.mk (op (A k)))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) := by
        rw [schemeStackMap_def]
        refine (Pseudofunctor.ofPresheaf.objEquiv (op (A k))).injective ?_
        rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
          Equiv.apply_symm_apply]
        rfl
      have hP : ((schemeStack (∐ A)).toSchPseudofunctor.map
            (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (∐ A))).symm (𝟙 (∐ A))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) :=
        rfl
      exact halpha.trans hP.symm)) ≪≫
      (Cat.Hom.toNatIso (η₁.naturality (Limits.Sigma.ι A k).op.toLoc)).app
        ((Pseudofunctor.ofPresheaf.objEquiv (op (∐ A))).symm (𝟙 (∐ A))) with he₁def
  set e₂ : ∀ k, (StackInGroupoids.yonedaEquiv (A k) X).functor.obj
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A k)) η₂) ≅
      (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj x₂ :=
    fun k => eqToIso (congrArg (η₂.app (.mk (op (A k)))).toFunctor.obj (by
      have halpha : ((schemeStackMap (Limits.Sigma.ι A k)).app (.mk (op (A k)))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) := by
        rw [schemeStackMap_def]
        refine (Pseudofunctor.ofPresheaf.objEquiv (op (A k))).injective ?_
        rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
          Equiv.apply_symm_apply]
        rfl
      have hP : ((schemeStack (∐ A)).toSchPseudofunctor.map
            (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (∐ A))).symm (𝟙 (∐ A))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) :=
        rfl
      exact halpha.trans hP.symm)) ≪≫
      (Cat.Hom.toNatIso (η₂.naturality (Limits.Sigma.ι A k).op.toLoc)).app
        ((Pseudofunctor.ofPresheaf.objEquiv (op (∐ A))).symm (𝟙 (∐ A))) with he₂def
  set φ : ∀ k, (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj x₁ ≅
      (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj x₂ :=
    fun k => (e₁ k).symm ≪≫
      (StackInGroupoids.yonedaEquiv (A k) X).functor.mapIso (h k) ≪≫ e₂ k with hφdef
  -- Glue them by fppf descent along the coproduct inclusions.
  have heq := Pseudofunctor.isEquivalence_toDescentData X.toSchPseudofunctor
    (fun k => Limits.Sigma.ι A k)
    (Precoverage.generate_mem_toGrothendieck (coproduct_summands_fppf_cover_general A))
  set T := X.toSchPseudofunctor.toDescentData (fun k => Limits.Sigma.ι A k) with hT
  have hαcomm : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ ∐ A) ⦃i₁ i₂ : K⦄ (f₁ : Y ⟶ A i₁) (f₂ : Y ⟶ A i₂)
      (hf₁ : f₁ ≫ Limits.Sigma.ι A i₁ = q) (hf₂ : f₂ ≫ Limits.Sigma.ι A i₂ = q),
      (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (φ i₁).hom ≫
          (T.obj x₂).hom q f₁ f₂ =
        (T.obj x₁).hom q f₁ f₂ ≫
          (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (φ i₂).hom := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hfm : f₁ = f₂ := (hmono i₁).right_cancellation f₁ f₂ (hf₁.trans hf₂.symm)
      subst hfm
      rw [(T.obj x₁).hom_self q f₁ hf₁, (T.obj x₂).hom_self q f₁ hf₁, Category.id_comp]
      exact Category.comp_id _
    · have hY : IsEmpty Y := hempty hi (hf₁.trans hf₂.symm)
      exact @Subsingleton.elim _ (hsub hY _ _) _ _
  set α : T.obj x₁ ≅ T.obj x₂ := Pseudofunctor.DescentData.isoMk φ hαcomm with hαdef
  have hαcomp : ∀ k, α.hom.hom k = (φ k).hom := by
    intro k
    rw [hαdef]
    rfl
  set ex : x₁ ≅ x₂ := T.preimageIso α with hexdef
  have hTmap : T.map ex.hom = α.hom := by
    rw [hexdef, Functor.preimageIso_hom, Functor.map_preimage]
  -- Coherence of the canonical evaluation isomorphisms with whiskering of the glued
  -- modification: naturality of the modification along the inclusion, at the identity.
  have hcoh : ∀ k, (StackInGroupoids.yonedaEquiv (A k) X).functor.map
        (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap (Limits.Sigma.ι A k))
          ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom) ≫
      (e₂ k).hom =
    (e₁ k).hom ≫ (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
      ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.map
        ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom) := by
    intro k
    set Γ := ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom with hΓdef
    set ptS := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ A)) (op (∐ A))).symm
      (𝟙 (∐ A)) with hptSdef
    set ptk := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (A k)) (op (A k))).symm
      (𝟙 (A k)) with hptkdef
    set smpt := ((schemeStackMap (Limits.Sigma.ι A k)).app (.mk (op (A k)))).toFunctor.obj ptk
      with hsmptdef
    set Fpt := ((schemeStack (∐ A)).toSchPseudofunctor.map
      (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj ptS with hFptdef
    have hpt : smpt = Fpt := by
      have halpha : ((schemeStackMap (Limits.Sigma.ι A k)).app (.mk (op (A k)))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) := by
        rw [schemeStackMap_def]
        refine (Pseudofunctor.ofPresheaf.objEquiv (op (A k))).injective ?_
        rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
          Equiv.apply_symm_apply]
        rfl
      have hP : ((schemeStack (∐ A)).toSchPseudofunctor.map
            (Limits.Sigma.ι A k).op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (∐ A))).symm (𝟙 (∐ A))) =
          ((Pseudofunctor.ofPresheaf.objEquiv (op (A k))).symm (𝟙 (A k) ≫ Limits.Sigma.ι A k)) :=
        rfl
      exact halpha.trans hP.symm
    have hmapeq : ∀ {C D : Type (u + 1)} [Category.{u, u + 1} C] [Category.{u, u + 1} D]
        (F : C ⥤ D) {Pt₁ Pt₂ : C}
        (h : Pt₁ = Pt₂), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
      intro C D _ _ F Pt₁ Pt₂ h
      cases h
      simp
    have hnat0 : (Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt ≫
        (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS =
      (η₁.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS ≫
        (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
          ((Γ.as.app (.mk (op (∐ A)))).toNatTrans.app ptS) :=
      congrArg (fun t => t.toNatTrans.app ptS)
        (Γ.as.naturality (Limits.Sigma.ι A k).op.toLoc)
    have hΓnat : eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        (Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt =
      (Γ.as.app (.mk (op (A k)))).toNatTrans.app smpt ≫
        eqToHom (congrArg (η₂.app (.mk (op (A k)))).toFunctor.obj hpt) := by
      have h1 := (Γ.as.app (.mk (op (A k)))).toNatTrans.naturality (eqToHom hpt)
      have e1 : (η₁.app (.mk (op (A k)))).toFunctor.map (eqToHom hpt) =
          eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) :=
        hmapeq _ hpt
      have e2 : (η₂.app (.mk (op (A k)))).toFunctor.map (eqToHom hpt) =
          eqToHom (congrArg (η₂.app (.mk (op (A k)))).toFunctor.obj hpt) :=
        hmapeq _ hpt
      exact (congrArg (· ≫ (Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt) e1.symm).trans
        (h1.trans (congrArg ((Γ.as.app (.mk (op (A k)))).toNatTrans.app smpt ≫ ·) e2))
    have hFkmap : (StackInGroupoids.yonedaEquiv (A k) X).functor.map
        (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap (Limits.Sigma.ι A k)) Γ) =
        (Γ.as.app (.mk (op (A k)))).toNatTrans.app smpt := rfl
    have hFmap : (StackInGroupoids.yonedaEquiv (∐ A) X).functor.map Γ =
        (Γ.as.app (.mk (op (∐ A)))).toNatTrans.app ptS := rfl
    have he₁hom : (e₁ k).hom =
        eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
          (η₁.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS := rfl
    have he₂hom : (e₂ k).hom =
        eqToHom (congrArg (η₂.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
          (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS := rfl
    rw [hFkmap, he₁hom, he₂hom, hFmap]
    have s1 : ((Γ.as.app (.mk (op (A k)))).toNatTrans.app smpt ≫
        eqToHom (congrArg (η₂.app (.mk (op (A k)))).toFunctor.obj hpt)) ≫
        (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS =
      (eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        (Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt) ≫
        (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS :=
      congrArg (· ≫ (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS)
        hΓnat.symm
    have s2 : (eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        (Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt) ≫
        (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS =
      eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        ((Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt ≫
          (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS) :=
      Category.assoc _ _ _
    have s3 : eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        ((Γ.as.app (.mk (op (A k)))).toNatTrans.app Fpt ≫
          (η₂.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS) =
      eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        ((η₁.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS ≫
          (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
            ((Γ.as.app (.mk (op (∐ A)))).toNatTrans.app ptS)) :=
      congrArg _ hnat0
    have s4 : eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        ((η₁.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS ≫
          (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
            ((Γ.as.app (.mk (op (∐ A)))).toNatTrans.app ptS)) =
      (eqToHom (congrArg (η₁.app (.mk (op (A k)))).toFunctor.obj hpt) ≫
        (η₁.naturality (Limits.Sigma.ι A k).op.toLoc).hom.toNatTrans.app ptS) ≫
        (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
          ((Γ.as.app (.mk (op (∐ A)))).toNatTrans.app ptS) :=
      (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans (s1.trans (s2.trans (s3.trans s4)))
  refine ⟨(StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex, fun k => ?_⟩
  -- Prescription: apply the faithful 2-Yoneda functor at `A k` and use coherence.
  apply (StackInGroupoids.yonedaEquiv (A k) X).functor.map_injective
  have hmmap : (StackInGroupoids.yonedaEquiv (∐ A) X).functor.map
      ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom = ex.hom := by
    have hspec : ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom =
        (StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimage ex.hom :=
      Functor.preimageIso_hom _ _
    rw [hspec]
    exact Functor.map_preimage _ _
  have hpull : (X.toSchPseudofunctor.map (Limits.Sigma.ι A k).op.toLoc).toFunctor.map
        ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.map
          ((StackInGroupoids.yonedaEquiv (∐ A) X).functor.preimageIso ex).hom) =
      (φ k).hom := by
    rw [hmmap, ← Pseudofunctor.toDescentData_map_hom, hTmap]
    exact hαcomp k
  have hφhom : (φ k).hom =
      (e₁ k).inv ≫
        (StackInGroupoids.yonedaEquiv (A k) X).functor.map (h k).hom ≫
          (e₂ k).hom := by
    show (((e₁ k).symm ≪≫ (StackInGroupoids.yonedaEquiv (A k) X).functor.mapIso (h k) ≪≫
      e₂ k).hom) = _
    exact rfl
  apply (cancel_mono (e₂ k).hom).mp
  have step1 := hcoh k
  rw [hpull, hφhom] at step1
  refine step1.trans ?_
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact rfl

end HodgeAtoms.Stack
