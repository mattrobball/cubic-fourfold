module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.scheme_pairing
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_evaluation

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The sections of a stack bundle at a test scheme are the maps from the structure sheaf to its
pullback, compatibly with sums, scalars and restriction. -/
theorem exists_carrier_section_hom_equiv_eval {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z) :
    ∃ τ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥(M.carrier.val.obj (op y)) ≃ (𝟙_ y.base.Modules ⟶ (M.pullback y).obj),
      (∀ y a, τ y a = ((M.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤)
          ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a)))) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (a b : ↥(M.carrier.val.obj (op y))),
        (M.pullback y).obj.unitHomEquivTop (τ y (a + b)) =
        (M.pullback y).obj.unitHomEquivTop (τ y a) + (M.pullback y).obj.unitHomEquivTop (τ y b)) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(y.base, ⊤)) (a : ↥(M.carrier.val.obj (op y))),
        (M.pullback y).obj.unitHomEquivTop (τ y (@HSMul.hSMul
          ((TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
            Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y)) _ _ _ r a)) =
        r • (M.pullback y).obj.unitHomEquivTop (τ y a)) ∧
      ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) a,
        τ y' (M.carrier.val.map f.op a) =
          (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
            (Scheme.Modules.pullback f.base).map (τ y a) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans M f).hom.hom := by
  let q (y : Z.toSchPseudofunctor.CoGrothendieck) :
      ↥(M.carrier.val.obj (op y)) ≃ Γ((M.pullback y).obj, ⊤) :=
    { toFun := fun a => ((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤)
        ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a)
      invFun := fun s => (M.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app (M.pullback y).obj).val.app (op ⊤) s)
      left_inv := fun a => by
        have h1 := congrArg (fun η => (η.app (M.pullback y).obj).val.app (op ⊤)
          ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a))
          (Scheme.Modules.pullbackId y.base).hom_inv_id
        have h2 := congrArg (fun η => (η.app (op (Over.mk (𝟙 y)))) a) (M.pullbackIso y).hom_inv_id
        exact (congrArg (fun z => (M.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) z) h1).trans h2
      right_inv := fun s => by
        have h1 := congrArg (fun η => (η.app (M.pullback y).obj).val.app (op ⊤) s)
          (Scheme.Modules.pullbackId y.base).inv_hom_id
        have h2 := congrArg (fun η => (η.app (op (Over.mk (𝟙 y))))
          (((Scheme.Modules.pullbackId y.base).inv.app (M.pullback y).obj).val.app (op ⊤) s))
          (M.pullbackIso y).inv_hom_id
        exact (congrArg (fun z => ((Scheme.Modules.pullbackId y.base).hom.app
          (M.pullback y).obj).val.app (op ⊤) z) h2).trans h1 }
  let τ (y : Z.toSchPseudofunctor.CoGrothendieck) := (q y).trans (M.pullback y).obj.unitHomEquivTop.symm
  have hτ (y) (a : ↥(M.carrier.val.obj (op y))) :
      (M.pullback y).obj.unitHomEquivTop (τ y a) = q y a := Equiv.apply_symm_apply _ _
  refine ⟨τ, fun _ _ => rfl, fun y a b => ?_, fun y r a => ?_, fun {y' y} f a => ?_⟩
  · refine (hτ y (a + b)).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hτ y a) (hτ y b)).symm)
    exact (congrArg (fun z => ((Scheme.Modules.pullbackId y.base).hom.app
      (M.pullback y).obj).val.app (op ⊤) z)
      (map_add ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom a b)).trans
      (map_add (((Scheme.Modules.pullbackId y.base).hom.app
        (M.pullback y).obj).val.app (op ⊤)).hom _ _)
  · refine (hτ y _).trans (Eq.trans ?_ (congrArg (r • ·) (hτ y a)).symm)
    exact (congrArg (fun z => ((Scheme.Modules.pullbackId y.base).hom.app
      (M.pullback y).obj).val.app (op ⊤) z)
      (map_smul ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom r a)).trans
      (map_smul (((Scheme.Modules.pullbackId y.base).hom.app
        (M.pullback y).obj).val.app (op ⊤)).hom r _)
  · have h := stackFiniteLocallyFree_carrier_map_unitHom M f (τ y a)
    have h1 : (M.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app (M.pullback y).obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop _ (τ y a))) = a :=
      (congrArg (q y).symm (hτ y a)).trans ((q y).symm_apply_apply a)
    rw [h1] at h
    apply (τ y').symm.injective
    exact ((τ y').symm_apply_apply _).trans h

theorem exists_carrier_section_hom_equiv {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z) :
    ∃ τ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥(M.carrier.val.obj (op y)) ≃ (𝟙_ y.base.Modules ⟶ (M.pullback y).obj),
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (a b : ↥(M.carrier.val.obj (op y))),
        (M.pullback y).obj.unitHomEquivTop (τ y (a + b)) =
        (M.pullback y).obj.unitHomEquivTop (τ y a) + (M.pullback y).obj.unitHomEquivTop (τ y b)) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(y.base, ⊤)) (a : ↥(M.carrier.val.obj (op y))),
        (M.pullback y).obj.unitHomEquivTop (τ y (@HSMul.hSMul
          ((TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
            Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y)) _ _ _ r a)) =
        r • (M.pullback y).obj.unitHomEquivTop (τ y a)) ∧
      ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) a,
        τ y' (M.carrier.val.map f.op a) =
          (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
            (Scheme.Modules.pullback f.base).map (τ y a) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans M f).hom.hom := by
  obtain ⟨v, -, h⟩ := exists_carrier_section_hom_equiv_eval M
  exact ⟨v,h⟩


/-- The sections of a stack bundle assembled from bundles on test schemes, as maps from the structure
sheaf to these bundles. -/
theorem exists_ofTrans_section_hom_equiv_eval {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    let M := stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp
    ∃ τ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥(M.carrier.val.obj (op y)) ≃ (𝟙_ y.base.Modules ⟶ (obj y).obj),
      (∀ y a, τ y a = ((M.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤)
          ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a)))) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (a b : ↥(M.carrier.val.obj (op y))),
        (obj y).obj.unitHomEquivTop (τ y (a + b)) =
        (obj y).obj.unitHomEquivTop (τ y a) + (obj y).obj.unitHomEquivTop (τ y b)) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(y.base, ⊤))
        (a : ↥(M.carrier.val.obj (op y))),
        (obj y).obj.unitHomEquivTop (τ y (@HSMul.hSMul
          ((TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
            Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y)) _ _ _ r a)) =
        r • (obj y).obj.unitHomEquivTop (τ y a)) ∧
      ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) a,
        τ y' (M.carrier.val.map f.op a) =
          (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
            (Scheme.Modules.pullback f.base).map (τ y a) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
            (trans f).hom.hom := by
  intro M
  obtain ⟨τ, he, h1, h2, h3⟩ := exists_carrier_section_hom_equiv_eval M
  refine ⟨τ, he, h1, h2, fun {y' y} f a => (h3 f a).trans ?_⟩
  exact congrArg (fun k : (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y' =>
    (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map (τ y a) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫ k.hom.hom)
    (stackFiniteLocallyFree_trans_ofTrans obj trans trans_id trans_comp f)

theorem exists_ofTrans_section_hom_equiv {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    let M := stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp
    ∃ τ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥(M.carrier.val.obj (op y)) ≃ (𝟙_ y.base.Modules ⟶ (obj y).obj),
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (a b : ↥(M.carrier.val.obj (op y))),
        (obj y).obj.unitHomEquivTop (τ y (a + b)) =
        (obj y).obj.unitHomEquivTop (τ y a) + (obj y).obj.unitHomEquivTop (τ y b)) ∧
      (∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(y.base, ⊤))
        (a : ↥(M.carrier.val.obj (op y))),
        (obj y).obj.unitHomEquivTop (τ y (@HSMul.hSMul
          ((TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
            Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y)) _ _ _ r a)) =
        r • (obj y).obj.unitHomEquivTop (τ y a)) ∧
      ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) a,
        τ y' (M.carrier.val.map f.op a) =
          (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
            (Scheme.Modules.pullback f.base).map (τ y a) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
            (trans f).hom.hom := by
  obtain ⟨v, -, h⟩ := exists_ofTrans_section_hom_equiv_eval obj trans trans_id trans_comp
  exact ⟨v,h⟩


/-- The dual of a stack bundle pairs with the bundle on every test scheme. The pairing is bilinear
and compatible with restriction, and where the bundle is free it is perfect. -/
theorem exists_dual_carrier_pairing_eval {Z : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Z) :
    let R := TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
    ∃ p : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥((stackFiniteLocallyFree_dual N).carrier.val.obj (op y)) →
          ↥(N.carrier.val.obj (op y)) → ↥(R.obj.obj (op y)),
      (∀ y s t, p y s t = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (((N.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))) ⊗ₘ
        (((stackFiniteLocallyFree_dual N).pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app ((stackFiniteLocallyFree_dual N).pullback y).obj).val.app (op ⊤)
          (((stackFiniteLocallyFree_dual N).pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)))) ≫ flfEval (N.pullback y))) ∧
      (∀ y s s' t, p y (s + s') t = p y s t + p y s' t) ∧
      (∀ y s t t', p y s (t + t') = p y s t + p y s t') ∧
      (∀ y (r : ↥(R.obj.obj (op y))) s t, p y (r • s) t = r * p y s t) ∧
      (∀ y (r : ↥(R.obj.obj (op y))) s t, p y s (r • t) = r * p y s t) ∧
      (∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) s t,
        p y' ((stackFiniteLocallyFree_dual N).carrier.val.map f.op s) (N.carrier.val.map f.op t) =
          R.obj.map f.op (p y s t)) ∧
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (I : Type u) [Finite I]
        (_ : (N.pullback y).obj ≅ SheafOfModules.free I) {n : ℕ}
        (b : Fin n → ↥(N.carrier.val.obj (op y))),
        Function.Bijective (fun c : Fin n → ↥(R.obj.obj (op y)) => ∑ i, c i • b i) →
        Function.Bijective (fun s => fun i => p y s (b i)) := by
  intro R
  obtain ⟨τ, hτ, τa, τs, τn⟩ := exists_carrier_section_hom_equiv_eval N
  obtain ⟨σ, hσ, σa, σs, σn⟩ := exists_ofTrans_section_hom_equiv_eval
    (fun y => (N.pullback y).dual)
    (fun f => FiniteLocallyFreeSheaf.pullbackDualIso f.base (N.pullback _) ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans N f).op).symm)
    (stackFiniteLocallyFree_dual_trans_id N)
    (fun f g => stackFiniteLocallyFree_dual_trans_comp N f g)
  let v (y : Z.toSchPseudofunctor.CoGrothendieck)
      (s : ↥((stackFiniteLocallyFree_dual N).carrier.val.obj (op y)))
      (t : ↥(N.carrier.val.obj (op y))) : Γ(𝟙_ y.base.Modules, ⊤) :=
    (𝟙_ y.base.Modules).unitHomEquivTop
      ((λ_ (𝟙_ y.base.Modules)).inv ≫ (τ y t ⊗ₘ σ y s) ≫ flfEval (N.pullback y))
  have vl (y) (s) (t) : v y s t =
      ((ρ_ (N.pullback y).obj).inv ≫ (N.pullback y).obj ◁ σ y s ≫ flfEval (N.pullback y)).app ⊤
        ((N.pullback y).obj.unitHomEquivTop (τ y t)) :=
    (congrArg _ (flfEval_sections_eq_comp_left (N.pullback y) (σ y s) (τ y t))).trans
      (Scheme.Modules.unitHomEquivTop_comp _ _ _)
  have vr (y) (s) (t) : v y s t =
      ((λ_ (N.pullback y).dual.obj).inv ≫ τ y t ▷ (N.pullback y).dual.obj ≫
        flfEval (N.pullback y)).app ⊤ ((N.pullback y).dual.obj.unitHomEquivTop (σ y s)) :=
    (congrArg _ (flfEval_sections_eq_comp_right (N.pullback y) (σ y s) (τ y t))).trans
      (Scheme.Modules.unitHomEquivTop_comp _ _ _)
  refine ⟨v, ?_, fun y s s' t => ?_, fun y s t t' => ?_, fun y r s t => ?_, fun y r s t => ?_,
    fun {y' y} f s t => ?_, fun y I _ e n b hb => ?_⟩
  · intro y s t
    unfold v
    rw [hτ, hσ]
    rfl
  · rw [vr, vr, vr]
    exact (congrArg _ (σa y s s')).trans (map_add _ _ _)
  · rw [vl, vl, vl]
    exact (congrArg _ (τa y t t')).trans (map_add _ _ _)
  · rw [vr, vr]
    exact (congrArg _ (σs y r s)).trans (Scheme.Modules.Hom.app_smul _ r _)
  · rw [vl, vl]
    exact (congrArg _ (τs y r t)).trans (Scheme.Modules.Hom.app_smul _ r _)
  · have h := flfEval_sections_pullback f.base (N.pullback y) (N.pullback y')
      (stackFiniteLocallyFree_trans N f) (σ y s) (τ y t)
    refine Eq.trans (congrArg₂ (fun a b => (𝟙_ y'.base.Modules).unitHomEquivTop
      ((λ_ (𝟙_ y'.base.Modules)).inv ≫ (a ⊗ₘ b) ≫ flfEval (N.pullback y'))) (τn f t) (σn f s)) ?_
    exact (congrArg _ h).trans (appTop_unitHomEquivTop f.base _).symm
  · let w : Fin n → Γ((N.pullback y).obj, ⊤) := fun i =>
      (N.pullback y).obj.unitHomEquivTop (τ y (b i))
    let κ : ↥(N.carrier.val.obj (op y)) ≃+ Γ((N.pullback y).obj, ⊤) :=
      { ((τ y).trans (N.pullback y).obj.unitHomEquivTop) with map_add' := τa y }
    have hw : Function.Bijective (fun c : Fin n → Γ(y.base, ⊤) => ∑ i, c i • w i) := by
      have hk (c : Fin n → ↥(R.obj.obj (op y))) :
          κ (∑ i, c i • b i) = ∑ i, (show Γ(y.base, ⊤) from c i) • w i :=
        (map_sum κ _ _).trans (Finset.sum_congr rfl fun i _ => τs y (c i) (b i))
      refine ⟨fun c c' h => hb.1 (κ.injective ((hk c).trans (h.trans (hk c').symm))), fun x => ?_⟩
      obtain ⟨c, hc⟩ := hb.2 (κ.symm x)
      exact ⟨c, (hk c).symm.trans ((congrArg κ hc).trans (κ.apply_symm_apply x))⟩
    have h := bijective_flfEval_sections_of_basis (N.pullback y) e w hw
    have hv (s) (i : Fin n) : v y s (b i) = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫
          (((N.pullback y).obj.unitHomEquivTop.symm (w i)) ⊗ₘ σ y s) ≫ flfEval (N.pullback y)) :=
      congrArg (fun k => (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (k ⊗ₘ σ y s) ≫ flfEval (N.pullback y)))
        (Equiv.symm_apply_apply _ _).symm
    refine ⟨fun s s' hs => (σ y).injective (h.1 (funext fun i =>
      (hv s i).symm.trans ((congrFun hs i).trans (hv s' i)))), fun c => ?_⟩
    obtain ⟨s₀, hs₀⟩ := h.2 c
    refine ⟨(σ y).symm s₀, funext fun i => (hv _ i).trans ?_⟩
    exact (congrArg (fun k => (𝟙_ y.base.Modules).unitHomEquivTop
      ((λ_ (𝟙_ y.base.Modules)).inv ≫ ((N.pullback y).obj.unitHomEquivTop.symm (w i) ⊗ₘ k) ≫
        flfEval (N.pullback y))) ((σ y).apply_symm_apply s₀)).trans (congrFun hs₀ i)


theorem exists_dual_carrier_pairing {Z : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Z) :
    let R := TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
    ∃ p : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        ↥((stackFiniteLocallyFree_dual N).carrier.val.obj (op y)) →
          ↥(N.carrier.val.obj (op y)) → ↥(R.obj.obj (op y)),
      (∀ y s s' t, p y (s + s') t = p y s t + p y s' t) ∧
      (∀ y s t t', p y s (t + t') = p y s t + p y s t') ∧
      (∀ y (r : ↥(R.obj.obj (op y))) s t, p y (r • s) t = r * p y s t) ∧
      (∀ y (r : ↥(R.obj.obj (op y))) s t, p y s (r • t) = r * p y s t) ∧
      (∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) s t,
        p y' ((stackFiniteLocallyFree_dual N).carrier.val.map f.op s) (N.carrier.val.map f.op t) =
          R.obj.map f.op (p y s t)) ∧
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (I : Type u) [Finite I]
        (_ : (N.pullback y).obj ≅ SheafOfModules.free I) {n : ℕ}
        (b : Fin n → ↥(N.carrier.val.obj (op y))),
        Function.Bijective (fun c : Fin n → ↥(R.obj.obj (op y)) => ∑ i, c i • b i) →
        Function.Bijective (fun s => fun i => p y s (b i)) := by
  obtain ⟨v, -, h⟩ := exists_dual_carrier_pairing_eval N
  exact ⟨v,h⟩

end HodgeAtoms.Stack
