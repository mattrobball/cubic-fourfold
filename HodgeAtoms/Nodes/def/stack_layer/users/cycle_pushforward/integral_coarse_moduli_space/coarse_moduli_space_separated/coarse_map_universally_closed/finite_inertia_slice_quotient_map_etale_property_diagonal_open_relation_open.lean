module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_phi_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_phi_related
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

/-!
# The relation of a descended representation is openly covered after fppf lifts to `B`
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- After lifting both projections of an étale presentation chart of `R.space` through `φ` to `B.space` along a flat, locally finitely presented, surjective cover of schemes, the base change of the represented relation map is an open immersion: its locus is the inverse image of the open subgroupoid inclusion `ι : P ⟶ R'` under the classifying morphism to `R'` (the equality locus of the two lifted `B` points, characterised by `phi_related`). -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_diagonal_open_relation_open"]
theorem finiteInertia_sliceQuotientMapEtalePropertyDiagonalOpenRelationOpen (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (hmatch0 : SpaceRepGroupoidMatch R0rep ε GP)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (ha' : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a')
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (B : SpaceRep (a0.vcomp f0) t),
      ∀ (R : SpaceRep f0 t) (φ : B.space ⟶ R.space),
        φ ≫ R.toBase = B.toBase →
        (∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
          φ.app b x = R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
            (B.objOf x).snd, (B.objOf x).iso⟩ ∧
          (R.objOf (φ.app b x)).snd = (B.objOf x).snd) →
        ∀ (π : EtalePresentation R.space) (πB : EtalePresentation B.space)
          (ψ : π.isEtaleAtlas.relativelyRepresentable.pullback π.a ⟶
            pullback (yoneda.preimage (π.a ≫ R.toBase))
              (yoneda.preimage (π.a ≫ R.toBase))),
          ψ ≫ pullback.fst _ _ =
              π.isEtaleAtlas.relativelyRepresentable.fst' π.a →
          ψ ≫ pullback.snd _ _ =
              π.isEtaleAtlas.relativelyRepresentable.snd π.a →
          ∃ (W : Scheme.{u})
            (p : W ⟶ pullback (yoneda.preimage (π.a ≫ R.toBase))
              (yoneda.preimage (π.a ≫ R.toBase))),
            Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
            ∃ x₁ x₂ : B.space.obj (op W),
              φ.app (op W) x₁ =
                π.a.app (op W) (p ≫ pullback.fst _ _) ∧
              φ.app (op W) x₂ =
                π.a.app (op W) (p ≫ pullback.snd _ _) ∧
              ∃ hsnd : (B.objOf x₁).snd = (B.objOf x₂).snd,
              ∃ (w : W ⟶ R')
                (hsrc' : (R'rep.objOf (ε'.hom.app (op W) w)).fst =
                  (B.objOf x₁).fst)
                (htgt' : (R'rep.objOf (ε'.hom.app (op W) w)).snd =
                  (B.objOf x₂).fst),
                (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).inv ≫
                    (B.objOf x₁).iso.hom ≫
                    (t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd) ≫
                    (B.objOf x₂).iso.inv ≫
                    (η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst =
                  ((eqToIso (congrArg (a'.app ⟨op W⟩).toFunctor.obj hsrc')).symm ≪≫
                      (R'rep.objOf (ε'.hom.app (op W) w)).iso ≪≫
                      eqToIso (congrArg (a'.app ⟨op W⟩).toFunctor.obj htgt')).hom ∧
                ∃ α : pullback ψ p ⟶ P,
                  IsPullback α (pullback.snd ψ p) ι w := by
  intro T t B R φ hφbase hφ π πB ψ hψ₁ hψ₂
  let rU : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let S₀ : Scheme.{u} := pullback rU rU
  let fst₀ : S₀ ⟶ π.U := pullback.fst rU rU
  let snd₀ : S₀ ⟶ π.U := pullback.snd rU rU
  -- Step 1: Apply phi_chart twice to get W, p : W ⟶ S₀, and lifts x₁, x₂.
  have hchart := finiteInertia_sliceQuotientMapEtalePropertyPhiChart
    X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj hmatch0
    a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch'
    ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat
    T t B R φ hφbase hφ
  obtain ⟨W₁, p₁, d₁, hcomm₁, hp₁flat, hp₁lfp, hp₁surj, _⟩ :=
    hchart S₀ (yoneda.map fst₀ ≫ π.a) πB
  obtain ⟨W, p₂, d₂, hcomm₂, hp₂flat, hp₂lfp, hp₂surj, _⟩ :=
    hchart W₁ (yoneda.map (p₁ ≫ snd₀) ≫ π.a) πB
  set p : W ⟶ S₀ := p₂ ≫ p₁ with hp
  haveI : Flat p₁ := hp₁flat
  haveI : Flat p₂ := hp₂flat
  haveI : LocallyOfFinitePresentation p₁ := hp₁lfp
  haveI : LocallyOfFinitePresentation p₂ := hp₂lfp
  haveI : Surjective p₁ := hp₁surj
  haveI : Surjective p₂ := hp₂surj
  have hpflat : Flat p := inferInstance
  have hplfp : LocallyOfFinitePresentation p := inferInstance
  have hpsurj : Surjective p := (AlgebraicGeometry.Surjective.comp_iff p₂ p₁).mpr hp₁surj
  set x₁ : B.space.obj (op W) := πB.a.app (op W) (p₂ ≫ d₁) with hx₁def
  set x₂ : B.space.obj (op W) := πB.a.app (op W) d₂ with hx₂def
  have hx₁ : φ.app (op W) x₁ = π.a.app (op W) (p ≫ fst₀) := by
    have hcomp1 : (yoneda.map (p₂ ≫ d₁) ≫ πB.a) ≫ φ =
        yoneda.map (p ≫ fst₀) ≫ π.a := by
      rw [yoneda.map_comp, Category.assoc, Category.assoc, ← Category.assoc (yoneda.map d₁) πB.a φ,
        hcomm₁, ← Category.assoc, ← yoneda.map_comp, ← Category.assoc, ← yoneda.map_comp,
        Category.assoc]
    have hh := congrFun (congrArg (fun τ => τ.app (op W)) hcomp1) (𝟙 W)
    simpa [hx₁def] using hh
  have hx₂ : φ.app (op W) x₂ = π.a.app (op W) (p ≫ snd₀) := by
    have hcomp2 : (yoneda.map d₂ ≫ πB.a) ≫ φ =
        yoneda.map (p ≫ snd₀) ≫ π.a := by
      rw [hcomm₂, ← Category.assoc, ← yoneda.map_comp, Category.assoc]
    have hh := congrFun (congrArg (fun τ => τ.app (op W)) hcomp2) (𝟙 W)
    simpa [hx₂def] using hh
  -- Step 2: Equal second components over T.
  have hsnd : (B.objOf x₁).snd = (B.objOf x₂).snd := by
    have hbase : B.toBase.app (op W) x₁ = B.toBase.app (op W) x₂ := by
      have h1 : B.toBase.app (op W) x₁ = R.toBase.app (op W) (φ.app (op W) x₁) := by
        have hh := congrFun (congrArg (fun τ => τ.app (op W)) hφbase) x₁
        exact hh.symm
      have h2 : B.toBase.app (op W) x₂ = R.toBase.app (op W) (φ.app (op W) x₂) := by
        have hh := congrFun (congrArg (fun τ => τ.app (op W)) hφbase) x₂
        exact hh.symm
      rw [h1, h2, hx₁, hx₂]
      have hπ : ∀ f : W ⟶ π.U,
          R.toBase.app (op W) (π.a.app (op W) f) = f ≫ rU := by
        intro f
        have hf : yoneda.map f ≫ (π.a ≫ R.toBase) = yoneda.map (f ≫ rU) := by
          rw [yoneda.map_comp]
          dsimp [rU]
          rw [yoneda.map_preimage]
        have hh := congrFun (congrArg (fun τ => τ.app (op W)) hf) (𝟙 W)
        simpa using hh
      rw [hπ (p ≫ fst₀), hπ (p ≫ snd₀), Category.assoc, Category.assoc]
      exact congrArg (p ≫ ·) pullback.condition
    apply (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective
    exact hbase
  -- Step 3: Construct the classifying morphism w : W ⟶ R' and its source/target/iso laws.
  have : IsIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst) := hηiso W _
  have : IsIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) := hηiso W _
  let isoW : (a'.app ⟨op W⟩).toFunctor.obj (B.objOf x₁).fst ≅
      (a'.app ⟨op W⟩).toFunctor.obj (B.objOf x₂).fst :=
    (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).symm ≪≫
      (B.objOf x₁).iso ≪≫
      (t.app ⟨op W⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫
      (B.objOf x₂).iso.symm ≪≫
      asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst)
  let cW : CategoricalPullback (a'.app ⟨op W⟩).toFunctor (a'.app ⟨op W⟩).toFunctor :=
    ⟨(B.objOf x₁).fst, (B.objOf x₂).fst, isoW⟩
  let w : W ⟶ R' := ε'.inv.app (op W) (R'rep.pointOf cW)
  have hε'w : ε'.hom.app (op W) w = R'rep.pointOf cW :=
    CategoryTheory.Iso.inv_hom_id_app_apply ε' (op W) _
  obtain ⟨Φ⟩ : Nonempty (R'rep.objOf (ε'.hom.app (op W) w) ≅ cW) :=
    (R'rep.pointOf_eq_iff).mp (by rw [R'rep.pointOf_objOf, hε'w])
  have hsrc' : (R'rep.objOf (ε'.hom.app (op W) w)).fst = (B.objOf x₁).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective
    exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.fst
  have htgt' : (R'rep.objOf (ε'.hom.app (op W) w)).snd = (B.objOf x₂).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective
    exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.snd
  have hwiso :
      (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).inv ≫
          (B.objOf x₁).iso.hom ≫
          (t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd) ≫
          (B.objOf x₂).iso.inv ≫
          (η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst =
        ((eqToIso (congrArg (a'.app ⟨op W⟩).toFunctor.obj hsrc')).symm ≪≫
            (R'rep.objOf (ε'.hom.app (op W) w)).iso ≪≫
            eqToIso (congrArg (a'.app ⟨op W⟩).toFunctor.obj htgt')).hom := by
    have hw := Φ.hom.w
    have hf : Φ.hom.fst = eqToHom hsrc' :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
    have hg : Φ.hom.snd = eqToHom htgt' :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
    rw [hf, hg] at hw
    simp only [eqToHom_map] at hw
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
    refine (cancel_epi (eqToHom (congrArg (a'.app ⟨op W⟩).toFunctor.obj hsrc'))).mp ?_
    simp only [← Category.assoc, eqToHom_trans]
    rw [show (congrArg (a'.app ⟨op W⟩).toFunctor.obj hsrc').trans
        (congrArg (a'.app ⟨op W⟩).toFunctor.obj hsrc').symm = rfl from proof_irrel _ _]
    simp only [eqToHom_refl, Category.id_comp]
    dsimp [cW, isoW] at hw
    simpa [Category.assoc] using hw
  -- Step 4: Restriction compatibility along any q : V ⟶ W.
  have hrestrict_point : ∀ (V : Scheme.{u}) (q : V ⟶ W)
      (hsnd' : (B.objOf (B.space.map q.op x₁)).snd = (B.objOf (B.space.map q.op x₂)).snd),
      R'rep.pointOf ⟨(B.objOf (B.space.map q.op x₁)).fst,
          (B.objOf (B.space.map q.op x₂)).fst,
          (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₁)).fst)).symm ≪≫
            (B.objOf (B.space.map q.op x₁)).iso ≪≫
            (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd') ≪≫
            (B.objOf (B.space.map q.op x₂)).iso.symm ≪≫
            asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₂)).fst)⟩ =
        ε'.hom.app (op V) (q ≫ w) := by
    intro V q hsnd'
    haveI : IsIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₁)).fst) :=
      hηiso V _
    haveI : IsIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₂)).fst) :=
      hηiso V _
    have hRHS : ε'.hom.app (op V) (q ≫ w) =
        R'rep.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' a' q.op).obj cW) := by
      have h1 : ε'.hom.app (op V) (q ≫ w) = R'rep.space.map q.op (ε'.hom.app (op W) w) :=
        ε'.hom.naturality_apply q.op w
      rw [h1, hε'w, ← R'rep.pointOf_restrict q.op cW]
    rw [hRHS, R'rep.pointOf_eq_iff]
    -- Compare the two objects via B.naturality q.op and η.naturality q.op.toLoc.
    let e₁ : B.objOf (B.space.map q.op x₁) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t q.op).obj (B.objOf x₁) :=
      (B.naturality q.op).app ⟨⟨x₁⟩⟩
    let e₂ : B.objOf (B.space.map q.op x₂) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t q.op).obj (B.objOf x₂) :=
      (B.naturality q.op).app ⟨⟨x₂⟩⟩
    have hf₁ : (B.objOf (B.space.map q.op x₁)).fst =
        ((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₁).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst
    have hf₂ : (B.objOf (B.space.map q.op x₂)).fst =
        ((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₂).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.fst
    have hs₁ : (B.objOf (B.space.map q.op x₁)).snd =
        ((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₁).snd := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.snd
    have hs₂ : (B.objOf (B.space.map q.op x₂)).snd =
        ((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₂).snd := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.snd
    have he₁w : ((a0.vcomp f0).app ⟨op V⟩).toFunctor.map (eqToHom hf₁) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t q.op (B.objOf x₁)).hom =
        (B.objOf (B.space.map q.op x₁)).iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map (eqToHom hs₁) := by
      have hw := e₁.hom.w
      have h1 : e₁.hom.fst = eqToHom hf₁ :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      have h2 : e₁.hom.snd = eqToHom hs₁ :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj T) _).subsingleton _ _).elim _ _
      rw [h1, h2] at hw
      exact hw
    have he₂w : ((a0.vcomp f0).app ⟨op V⟩).toFunctor.map (eqToHom hf₂) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t q.op (B.objOf x₂)).hom =
        (B.objOf (B.space.map q.op x₂)).iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map (eqToHom hs₂) := by
      have hw := e₂.hom.w
      have h1 : e₂.hom.fst = eqToHom hf₂ :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      have h2 : e₂.hom.snd = eqToHom hs₂ :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj T) _).subsingleton _ _).elim _ _
      rw [h1, h2] at hw
      exact hw
    refine ⟨CategoricalPullback.mkIso (eqToIso hf₁) (eqToIso hf₂) ?_⟩
    -- Commutativity of the iso-comma morphism between c(q) and map(q.op)(cW).
    have : IsIso ((η.app (.mk (op V))).toNatTrans.app
        (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₁).fst)) :=
      hηiso V _
    have hηnat₁ :
        (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₁).fst) ≫
          (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst =
        ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst) := by
      exact congrArg (fun τ => τ.toNatTrans.app (B.objOf x₁).fst) (η.naturality q.op.toLoc)
    have hηnat₂ :
        (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₂).fst) ≫
          (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst =
        ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) := by
      exact congrArg (fun τ => τ.toNatTrans.app (B.objOf x₂).fst) (η.naturality q.op.toLoc)
    have hη₁_inv :
        (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).inv =
        (asIso ((η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              (B.objOf x₁).fst))).inv ≫
          ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst := by
      refine (cancel_epi ((η.app (.mk (op V))).toNatTrans.app
        (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          (B.objOf x₁).fst))).mp ?_
      rw [← Category.assoc, hηnat₁, Category.assoc, ← Functor.map_comp,
        show (η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst ≫
            (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).inv = 𝟙 _ from
          Iso.hom_inv_id (asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst))]
      rw [CategoryTheory.Functor.map_id]
      rw [show ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst ≫
          𝟙 ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            (((a0.vcomp f0).app ⟨op W⟩).toFunctor.obj (B.objOf x₁).fst)) =
          ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst from
        Category.comp_id _]
      rw [← Category.assoc,
        show (η.app (.mk (op V))).toNatTrans.app _ ≫
            (asIso ((η.app (.mk (op V))).toNatTrans.app _)).inv = 𝟙 _ from
          Iso.hom_inv_id (asIso ((η.app (.mk (op V))).toNatTrans.app _)),
        Category.id_comp]
    have hη₂_inv :
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) ≫
          (a'.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst =
        ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst ≫
          (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              (B.objOf x₂).fst) := by
      refine (cancel_epi (((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app
        (B.objOf x₂).fst)).mp ?_
      refine (cancel_mono ((a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst)).mp ?_
      simp only [Category.assoc]
      have hL : (a'.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst ≫
          (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst = 𝟙 _ :=
        Iso.inv_hom_id_app (Cat.Hom.toNatIso (a'.naturality q.op.toLoc)) (B.objOf x₂).fst
      have hR : ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst ≫
          ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst = 𝟙 _ :=
        Iso.hom_inv_id_app (Cat.Hom.toNatIso ((a0.vcomp f0).naturality q.op.toLoc)) (B.objOf x₂).fst
      rw [hL]
      rw [show (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) ≫
          𝟙 ((a'.app ⟨op W⟩ ≫ X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            (B.objOf x₂).fst) =
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) from
        Category.comp_id _]
      rw [show ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst ≫
          ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst ≫
          (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₂).fst) ≫
          (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst =
          (((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst ≫
            ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst) ≫
          (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (B.objOf x₂).fst) ≫
          (a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).fst
        by simp only [Category.assoc]]
      rw [hR, Category.id_comp]
      exact hηnat₂.symm
    have hη_eq₁ :
        (a'.app ⟨op V⟩).toFunctor.map (eqToHom hf₁) ≫
          (asIso ((η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              (B.objOf x₁).fst))).inv =
        (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₁)).fst)).inv ≫
          ((a0.vcomp f0).app ⟨op V⟩).toFunctor.map (eqToHom hf₁) := by
      have hnat := (η.app (.mk (op V))).toNatTrans.naturality (eqToHom hf₁)
      refine (cancel_epi ((η.app (.mk (op V))).toNatTrans.app
        (B.objOf (B.space.map q.op x₁)).fst)).mp ?_
      rw [← Category.assoc, ← hnat, Category.assoc,
        show (η.app (.mk (op V))).toNatTrans.app _ ≫
            (asIso ((η.app (.mk (op V))).toNatTrans.app _)).inv = 𝟙 _ from
          Iso.hom_inv_id (asIso ((η.app (.mk (op V))).toNatTrans.app _)),
        Category.comp_id, ← Category.assoc,
        show (η.app (.mk (op V))).toNatTrans.app _ ≫
            (asIso ((η.app (.mk (op V))).toNatTrans.app _)).inv = 𝟙 _ from
          Iso.hom_inv_id (asIso ((η.app (.mk (op V))).toNatTrans.app _)),
        Category.id_comp]
    have hη_eq₂ :
        ((a0.vcomp f0).app ⟨op V⟩).toFunctor.map (eqToHom hf₂) ≫
          (η.app (.mk (op V))).toNatTrans.app
            (((schemeStack U').toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              (B.objOf x₂).fst) =
        (η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₂)).fst ≫
          (a'.app ⟨op V⟩).toFunctor.map (eqToHom hf₂) :=
      (η.app (.mk (op V))).toNatTrans.naturality (eqToHom hf₂)
    have htnat :
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd)) ≫
          (t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).snd =
        (t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₁).snd ≫
          (t.app ⟨op V⟩).toFunctor.map
            (((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.map (eqToHom hsnd)) :=
      (t.naturality q.op.toLoc).inv.toNatTrans.naturality (eqToHom hsnd)
    have hteq :
        (t.app ⟨op V⟩).toFunctor.map (eqToHom hs₁) ≫
          (t.app ⟨op V⟩).toFunctor.map
            (((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.map (eqToHom hsnd)) =
        (t.app ⟨op V⟩).toFunctor.map (eqToHom hsnd') ≫
          (t.app ⟨op V⟩).toFunctor.map (eqToHom hs₂) := by
      simp only [eqToHom_map, eqToHom_trans]
    have hmid :
        ((a0.vcomp f0).naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₁).iso.hom ≫
          (t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₁).snd =
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t q.op (B.objOf x₁)).hom := by
      simp [TauCeti.Stack.twoFiberProduct.mapIso]
    have he₂w_inv :
        (t.app ⟨op V⟩).toFunctor.map (eqToHom hs₂) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t q.op (B.objOf x₂)).inv =
        (B.objOf (B.space.map q.op x₂)).iso.inv ≫
          ((a0.vcomp f0).app ⟨op V⟩).toFunctor.map (eqToHom hf₂) := by
      refine (cancel_epi (B.objOf (B.space.map q.op x₂)).iso.hom).mp ?_
      refine (cancel_mono (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u}
        (a0.vcomp f0) t q.op (B.objOf x₂)).hom).mp ?_
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact he₂w.symm
    have hmid₂ :
        (t.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).snd ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₂).iso.inv ≫
          ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst =
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t q.op (B.objOf x₂)).inv := by
      simp [TauCeti.Stack.twoFiberProduct.mapIso]
    have ht_inv_hom :
        (t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).snd ≫
          (t.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).snd = 𝟙 _ :=
      Iso.inv_hom_id_app (Cat.Hom.toNatIso (t.naturality q.op.toLoc)) (B.objOf x₂).snd
    -- Assemble the whole equation from left to right.
    change (a'.app ⟨op V⟩).toFunctor.map (eqToHom hf₁) ≫
        ((a'.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₁).fst ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((asIso ((η.app (.mk (op W))).toNatTrans.app (B.objOf x₁).fst)).inv ≫
              (B.objOf x₁).iso.hom ≫
              (t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd) ≫
              (B.objOf x₂).iso.inv ≫
              (η.app (.mk (op W))).toNatTrans.app (B.objOf x₂).fst) ≫
          (a'.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst) =
      ((asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₁)).fst)).inv ≫
          (B.objOf (B.space.map q.op x₁)).iso.hom ≫
          (t.app ⟨op V⟩).toFunctor.map (eqToHom hsnd') ≫
          (B.objOf (B.space.map q.op x₂)).iso.inv ≫
          (η.app (.mk (op V))).toNatTrans.app (B.objOf (B.space.map q.op x₂)).fst) ≫
        (a'.app ⟨op V⟩).toFunctor.map (eqToHom hf₂)
    simp only [Functor.map_comp, Category.assoc]
    have hinsert :
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₁).iso.hom ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd)) ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₂).iso.inv ≫
          ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst =
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₁).iso.hom ≫
          (t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₁).snd ≫
          (t.app ⟨op V⟩).toFunctor.map
            (((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.map (eqToHom hsnd)) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u}
            (a0.vcomp f0) t q.op (B.objOf x₂)).inv := by
      calc _
        _ = (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₁).iso.hom ≫
              ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
                ((t.app ⟨op W⟩).toFunctor.map (eqToHom hsnd)) ≫
              ((t.naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).snd ≫
                (t.naturality q.op.toLoc).hom.toNatTrans.app (B.objOf x₂).snd)) ≫
              (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map (B.objOf x₂).iso.inv ≫
              ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst := by
            rw [ht_inv_hom]
            refine congrArg ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
              (B.objOf x₁).iso.hom ≫ ·) ?_
            refine congrArg (· ≫ (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
              (B.objOf x₂).iso.inv ≫
              ((a0.vcomp f0).naturality q.op.toLoc).inv.toNatTrans.app (B.objOf x₂).fst) ?_
            exact (Category.comp_id _).symm
        _ = _ := by
            simp only [Category.assoc]
            rw [reassoc_of% htnat, hmid₂]
    rw [reassoc_of% hη₁_inv, reassoc_of% hη_eq₁, hη₂_inv, reassoc_of% hinsert]
    rw [reassoc_of% hmid]
    rw [reassoc_of% he₁w, reassoc_of% hteq, reassoc_of% he₂w_inv, hη_eq₂]
  -- Step 5: Symmetric Yoneda equivalence for the pullback square.
  have hrel_iff : ∀ (V : Scheme.{u}) (q : V ⟶ W),
      (∃ r : V ⟶ π.isEtaleAtlas.relativelyRepresentable.pullback π.a, r ≫ ψ = q ≫ p) ↔
        (∃ g : V ⟶ P, g ≫ ι = q ≫ w) := by
    intro V q
    set x₁' : B.space.obj (op V) := B.space.map q.op x₁ with hx₁'
    set x₂' : B.space.obj (op V) := B.space.map q.op x₂ with hx₂'
    have hφx₁' : φ.app (op V) x₁' = π.a.app (op V) (q ≫ p ≫ fst₀) := by
      calc φ.app (op V) x₁'
        _ = R.space.map q.op (φ.app (op W) x₁) := φ.naturality_apply q.op x₁
        _ = R.space.map q.op (π.a.app (op W) (p ≫ fst₀)) := by rw [hx₁]
        _ = π.a.app (op V) ((yoneda.obj π.U).map q.op (show (yoneda.obj π.U).obj (op W) from p ≫ fst₀)) :=
            (π.a.naturality_apply q.op (show (yoneda.obj π.U).obj (op W) from p ≫ fst₀)).symm
        _ = π.a.app (op V) (q ≫ p ≫ fst₀) := rfl
    have hφx₂' : φ.app (op V) x₂' = π.a.app (op V) (q ≫ p ≫ snd₀) := by
      calc φ.app (op V) x₂'
        _ = R.space.map q.op (φ.app (op W) x₂) := φ.naturality_apply q.op x₂
        _ = R.space.map q.op (π.a.app (op W) (p ≫ snd₀)) := by rw [hx₂]
        _ = π.a.app (op V) ((yoneda.obj π.U).map q.op (show (yoneda.obj π.U).obj (op W) from p ≫ snd₀)) :=
            (π.a.naturality_apply q.op (show (yoneda.obj π.U).obj (op W) from p ≫ snd₀)).symm
        _ = π.a.app (op V) (q ≫ p ≫ snd₀) := rfl
    have hrel_eq : (∃ r : V ⟶ π.isEtaleAtlas.relativelyRepresentable.pullback π.a, r ≫ ψ = q ≫ p) ↔
        φ.app (op V) x₁' = φ.app (op V) x₂' := by
      constructor
      · rintro ⟨r, hr⟩
        have h1 : r ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a = q ≫ p ≫ fst₀ := by
          rw [← hψ₁, ← Category.assoc, hr, Category.assoc]
        have h2 : r ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a = q ≫ p ≫ snd₀ := by
          rw [← hψ₂, ← Category.assoc, hr, Category.assoc]
        rw [hφx₁', hφx₂', ← h1, ← h2]
        have hw : π.isEtaleAtlas.relativelyRepresentable.fst π.a ≫ π.a =
            yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd π.a) ≫ π.a :=
          π.isEtaleAtlas.relativelyRepresentable.w π.a
        have hh := congrFun (congrArg (fun τ => τ.app (op V)) hw) r
        have hfst_eq : (π.isEtaleAtlas.relativelyRepresentable.fst π.a).app (op V) r =
            r ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a := by
          have hpre : yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' π.a) =
              π.isEtaleAtlas.relativelyRepresentable.fst π.a := yoneda.map_preimage _
          exact congrFun (congrArg (fun τ => τ.app (op V)) hpre.symm) r
        change π.a.app (op V) ((π.isEtaleAtlas.relativelyRepresentable.fst π.a).app (op V) r) =
            π.a.app (op V) ((yoneda.map (π.isEtaleAtlas.relativelyRepresentable.snd π.a)).app (op V) r) at hh
        rw [hfst_eq] at hh
        simpa using hh
      · intro h
        have hcomm : yoneda.map (q ≫ p ≫ fst₀) ≫ π.a = yoneda.map (q ≫ p ≫ snd₀) ≫ π.a := by
          let a₁ : (yoneda.obj π.U).obj (op V) := q ≫ p ≫ fst₀
          let a₂ : (yoneda.obj π.U).obj (op V) := q ≫ p ≫ snd₀
          apply NatTrans.ext
          funext D
          ext f
          change π.a.app (op (unop D)) (f ≫ a₁) = π.a.app (op (unop D)) (f ≫ a₂)
          have hq : π.a.app (op (unop D)) (f ≫ a₁) = R.space.map f.op (π.a.app (op V) a₁) :=
            π.a.naturality_apply f.op a₁
          have hq2 : π.a.app (op (unop D)) (f ≫ a₂) = R.space.map f.op (π.a.app (op V) a₂) :=
            π.a.naturality_apply f.op a₂
          rw [hq, hq2, show π.a.app (op V) a₁ = φ.app (op V) x₁' from hφx₁'.symm,
            show π.a.app (op V) a₂ = φ.app (op V) x₂' from hφx₂'.symm, h]
        let r : V ⟶ π.isEtaleAtlas.relativelyRepresentable.pullback π.a :=
          π.isEtaleAtlas.relativelyRepresentable.lift' (g := π.a) (q ≫ p ≫ fst₀) (q ≫ p ≫ snd₀) hcomm
        refine ⟨r, pullback.hom_ext ?_ ?_⟩
        · rw [Category.assoc, hψ₁]
          exact π.isEtaleAtlas.relativelyRepresentable.lift'_fst (g := π.a) _ _ hcomm
        · rw [Category.assoc, hψ₂]
          exact π.isEtaleAtlas.relativelyRepresentable.lift'_snd (g := π.a) _ _ hcomm
    have hrelated := finiteInertia_sliceQuotientMapEtalePropertyPhiRelated
      X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj hmatch0
      a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's hGR't hmatch'
      ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat
      T t B R φ hφbase hφ (op V) x₁' x₂'
    rw [hrel_eq, hrelated]
    constructor
    · rintro ⟨g, _hsrc0, _htgt0, hsnd', hsrc'', htgt'', heq⟩
      refine ⟨g, ?_⟩
      haveI : IsIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₁').fst) := hηiso V _
      haveI : IsIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₂').fst) := hηiso V _
      have hpoint_eq : R'rep.pointOf ⟨(B.objOf x₁').fst, (B.objOf x₂').fst,
          (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₁').fst)).symm ≪≫
            (B.objOf x₁').iso ≪≫
            (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd') ≪≫
            (B.objOf x₂').iso.symm ≪≫
            asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₂').fst)⟩ =
          ε'.hom.app (op V) (g ≫ ι) := by
        rw [← R'rep.pointOf_objOf (ε'.hom.app (op V) (g ≫ ι)), R'rep.pointOf_eq_iff]
        refine ⟨CategoricalPullback.mkIso (eqToIso hsrc''.symm) (eqToIso htgt''.symm) ?_⟩
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_map]
        have heq' : (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₁').fst)).inv ≫
            (B.objOf x₁').iso.hom ≫
            (t.app ⟨op V⟩).toFunctor.map (eqToHom hsnd') ≫
            (B.objOf x₂').iso.inv ≫
            (η.app (.mk (op V))).toNatTrans.app (B.objOf x₂').fst =
            eqToHom (congrArg (a'.app ⟨op V⟩).toFunctor.obj hsrc'').symm ≫
              (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι))).iso.hom ≫
              eqToHom (congrArg (a'.app ⟨op V⟩).toFunctor.obj htgt'') := by
          simpa [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Category.assoc] using heq
        have h2 := congrArg (· ≫ eqToHom (congrArg (a'.app ⟨op V⟩).toFunctor.obj htgt'').symm) heq'
        dsimp only at h2
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
        simpa [Category.assoc] using h2.symm
      have hεeq : ε'.hom.app (op V) (g ≫ ι) = ε'.hom.app (op V) (q ≫ w) := by
        rw [← hpoint_eq, hrestrict_point V q hsnd']
      have hinj := congrArg (ε'.inv.app (op V)) hεeq
      simpa [CategoryTheory.Iso.hom_inv_id_app_apply] using hinj
    · rintro ⟨g, hg⟩
      have hsnd' : (B.objOf x₁').snd = (B.objOf x₂').snd := by
        have h1 : B.toBase.app (op V) x₁' = B.toBase.app (op V) x₂' := by
          rw [hx₁', hx₂', B.toBase.naturality_apply q.op x₁, B.toBase.naturality_apply q.op x₂]
          have hbaseW : B.toBase.app (op W) x₁ = B.toBase.app (op W) x₂ :=
            congrArg (Pseudofunctor.ofPresheaf.objEquiv (op W)) hsnd
          exact congrArg ((yoneda.obj T).map q.op) hbaseW
        apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
        exact h1
      have hpt : ε'.hom.app (op V) (g ≫ ι) =
          R'rep.pointOf ⟨(B.objOf x₁').fst, (B.objOf x₂').fst,
            (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₁').fst)).symm ≪≫
              (B.objOf x₁').iso ≪≫
              (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd') ≪≫
              (B.objOf x₂').iso.symm ≪≫
              asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₂').fst)⟩ := by
        rw [hg, hrestrict_point V q hsnd']
      obtain ⟨Ψ⟩ : Nonempty (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι)) ≅
          ⟨(B.objOf x₁').fst, (B.objOf x₂').fst,
            (asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₁').fst)).symm ≪≫
              (B.objOf x₁').iso ≪≫
              (t.app ⟨op V⟩).toFunctor.mapIso (eqToIso hsnd') ≪≫
              (B.objOf x₂').iso.symm ≪≫
              asIso ((η.app (.mk (op V))).toNatTrans.app (B.objOf x₂').fst)⟩) :=
        (R'rep.pointOf_eq_iff).mp (by rw [R'rep.pointOf_objOf, hpt])
      have hsrc'' : (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι))).fst = (B.objOf x₁').fst := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
        exact Pseudofunctor.ofPresheaf.eq_of_hom Ψ.hom.fst
      have htgt'' : (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι))).snd = (B.objOf x₂').fst := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
        exact Pseudofunctor.ofPresheaf.eq_of_hom Ψ.hom.snd
      have hsrc0 : (R0rep.objOf (ε.hom.app (op V) g)).fst = (B.objOf x₁').fst := by
        have hR0 : (R0rep.objOf (ε.hom.app (op V) g)).fst = ⟨⟨g ≫ GP.source⟩⟩ := by
          have h1 : R0rep.toSource.app (op V) (ε.hom.app (op V) g) = g ≫ GP.source := by
            have hh := congrFun (congrArg (fun τ => τ.app (op V)) hεs) g
            simpa using hh
          rw [SpaceRep.toSource_app] at h1
          apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
          exact h1
        have hR' : (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι))).fst = ⟨⟨(g ≫ ι) ≫ s'⟩⟩ := by
          have h1 : R'rep.toSource.app (op V) (ε'.hom.app (op V) (g ≫ ι)) = (g ≫ ι) ≫ s' := by
            have hh := congrFun (congrArg (fun τ => τ.app (op V)) hε's) (g ≫ ι)
            simpa using hh
          rw [SpaceRep.toSource_app] at h1
          apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
          exact h1
        rw [hR0, show g ≫ GP.source = (g ≫ ι) ≫ s' by rw [Category.assoc, hGPs], ← hR', hsrc'']
      have htgt0 : (R0rep.objOf (ε.hom.app (op V) g)).snd = (B.objOf x₂').fst := by
        have hR0 : (R0rep.objOf (ε.hom.app (op V) g)).snd = ⟨⟨g ≫ GP.target⟩⟩ := by
          have h1 : R0rep.toBase.app (op V) (ε.hom.app (op V) g) = g ≫ GP.target := by
            have hh := congrFun (congrArg (fun τ => τ.app (op V)) hεt) g
            simpa using hh
          apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
          exact h1
        have hR' : (R'rep.objOf (ε'.hom.app (op V) (g ≫ ι))).snd = ⟨⟨(g ≫ ι) ≫ t'⟩⟩ := by
          have h1 : R'rep.toBase.app (op V) (ε'.hom.app (op V) (g ≫ ι)) = (g ≫ ι) ≫ t' := by
            have hh := congrFun (congrArg (fun τ => τ.app (op V)) hε't) (g ≫ ι)
            simpa using hh
          apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
          exact h1
        rw [hR0, show g ≫ GP.target = (g ≫ ι) ≫ t' by rw [Category.assoc, hGPt], ← hR', htgt'']
      refine ⟨g, hsrc0, htgt0, hsnd', hsrc'', htgt'', ?_⟩
      have hw := Ψ.hom.w
      have hf1 : Ψ.hom.fst = eqToHom hsrc'' :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      have hf2 : Ψ.hom.snd = eqToHom htgt'' :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      rw [hf1, hf2] at hw
      simp only [eqToHom_map] at hw
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
      refine (cancel_epi (eqToHom (congrArg (a'.app ⟨op V⟩).toFunctor.obj hsrc''))).mp ?_
      simp only [← Category.assoc, eqToHom_trans]
      rw [show (congrArg (a'.app ⟨op V⟩).toFunctor.obj hsrc'').trans
          (congrArg (a'.app ⟨op V⟩).toFunctor.obj hsrc'').symm = rfl from proof_irrel _ _]
      simp only [eqToHom_refl, Category.id_comp]
      simpa [Category.assoc] using hw
  -- Step 6: Build α and prove IsPullback α (pullback.snd ψ p) ι w.
  have hα_ex := (hrel_iff (pullback ψ p) (pullback.snd ψ p)).mp
    ⟨pullback.fst ψ p, pullback.condition⟩
  obtain ⟨α, hα⟩ := hα_ex
  haveI : Mono ψ := by
    refine ⟨fun {V} r₁ r₂ h => ?_⟩
    apply π.isEtaleAtlas.relativelyRepresentable.hom_ext
    · have h1 : r₁ ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a =
          r₂ ≫ π.isEtaleAtlas.relativelyRepresentable.fst' π.a := by
        rw [← hψ₁, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pullback.fst rU rU) h
      have hfst : yoneda.map (π.isEtaleAtlas.relativelyRepresentable.fst' π.a) =
          π.isEtaleAtlas.relativelyRepresentable.fst π.a := yoneda.map_preimage _
      rw [← hfst, ← yoneda.map_comp, ← yoneda.map_comp, h1]
    · have h2 : r₁ ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a =
          r₂ ≫ π.isEtaleAtlas.relativelyRepresentable.snd π.a := by
        rw [← hψ₂, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pullback.snd rU rU) h
      exact h2
  refine ⟨W, p, hpflat, hplfp, hpsurj, x₁, x₂, hx₁, hx₂, hsnd, w, hsrc', htgt', hwiso, α, ?_⟩
  refine IsPullback.mk' hα ?_ ?_
  · intro V φ₁ φ₂ h1 h2
    exact (cancel_mono (pullback.snd ψ p)).mp h2
  · intro V g q h
    obtain ⟨r, hr⟩ := (hrel_iff V q).mpr ⟨g, h⟩
    refine ⟨pullback.lift r q hr, ?_, pullback.lift_snd r q hr⟩
    apply (cancel_mono ι).mp
    rw [Category.assoc, hα, pullback.lift_snd_assoc, h]

end HodgeAtoms.Stack
