module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import TauCeti.LinearAlgebra.Basis.Semilinear
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry

/-!
# The coarse degree is multiplicative
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W`, `V`, `U` be integral closed substacks of stacks `X`, `Y`, `Z` over a field `k`, and
`r : W ⟶ V`, `s : V ⟶ U`, `t : W ⟶ U` morphisms over `k` such that `t` followed by the inclusion of
`U` is isomorphic to `r`, then `s`, then the inclusion of `U`. If `r`, `s`, `t` have coarse degrees
`a`, `b`, `c`, then `c = a * b`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp"]
theorem HasCoarseDegree.comp {k : Type u} [Field k]
    {X Y Z : StackOver (Spec (CommRingCat.of k))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y} {U : IntegralClosedSubstack Z}
    {r : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)}
    {s : StackOver.Hom (V.W.toStackOver Y) (U.W.toStackOver Z)}
    {t : StackOver.Hom (W.W.toStackOver X) (U.W.toStackOver Z)} {a b c : ℕ}
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ U.W.toStack.toSchPseudofunctor from
        t.left) ≫
        (show U.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
          (U.W.inclusionOver Z).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ U.W.toStack.toSchPseudofunctor from s.left) ≫
        (show U.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
          (U.W.inclusionOver Z).left)))
    (hr : HasCoarseDegree W V r a) (hs : HasCoarseDegree V U s b)
    (ht : HasCoarseDegree W U t c) : c = a * b := by
  let mW := selectedCoarseDenseAffineOpen X W
  let mV := selectedCoarseDenseAffineOpen Y V
  let mU := selectedCoarseDenseAffineOpen Z U
  obtain ⟨Ar, Br, gr, hArInt, hBrInt, hgrDom, fr, jAr, jBr, hfrDense, ⟨mod_r⟩,
    hArAff, hArNe, hBrAff, hBrNe, hjArOpen, hjArDense, hjBrOpen, hjBrDense, hsq_r, hdeg_r⟩ := hr
  obtain ⟨As, Bs, gs, hAsInt, hBsInt, hgsDom, fs, jAs, jBs, hfsDense, ⟨mod_s⟩,
    hAsAff, hAsNe, hBsAff, hBsNe, hjAsOpen, hjAsDense, hjBsOpen, hjBsDense, hsq_s, hdeg_s⟩ := hs
  obtain ⟨At, Bt, gt, hAtInt, hBtInt, hgtDom, ft, jAt, jBt, hftDense, ⟨mod_t⟩,
    hAtAff, hAtNe, hBtAff, hBtNe, hjAtOpen, hjAtDense, hjBtOpen, hjBtDense, hsq_t, hdeg_t⟩ := ht
  have hft_eq : ft.left = fr.left ≫ fs.left := by
    obtain ⟨e⟩ := hcomm
    have equalHom (T : Scheme.{u})
        (p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} mU.1.left.obj).obj ⟨Opposite.op T⟩) (u v : p ⟶ q) :
        u = v := Subsingleton.elim u v
    have hmod_comp : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mW.2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (fr.left ≫ fs.left).hom))
        (t.left.vcomp mU.2.1.left)) := by
      refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                  { app := fun x => homOfEq mU.1.left.obj ?_
                    naturality := fun _ _ _ => equalHom T _ _ _ _ }
                naturality := fun {a b} f => by
                  rcases b with ⟨⟨T⟩⟩
                  ext x
                  exact equalHom T _ _ _ _ }⟩
      have hr_pt : fr.left.hom.app (Opposite.op T)
            (pt mW.1.left.obj ((mW.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
          pt mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
        hom_eq mV.1.left.obj ((mod_r.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hs_pt : fs.left.hom.app (Opposite.op T)
            (pt mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
              ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x))) =
          pt mU.1.left.obj ((mU.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((s.left.app ⟨Opposite.op T⟩).toFunctor.obj
              ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x))) :=
        hom_eq mU.1.left.obj
          ((mod_s.app ⟨Opposite.op T⟩).toNatTrans.app ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x))
      have hsr_t : (t.left.app ⟨Opposite.op T⟩).toFunctor.obj x ⟶
          (s.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x) :=
        CategoryTheory.ObjectProperty.homMk ((e.hom.as.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hcomm_pt : pt mU.1.left.obj
            ((mU.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
              ((t.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
          pt mU.1.left.obj ((mU.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((s.left.app ⟨Opposite.op T⟩).toFunctor.obj
              ((r.left.app ⟨Opposite.op T⟩).toFunctor.obj x))) :=
        hom_eq mU.1.left.obj ((mU.2.1.left.app ⟨Opposite.op T⟩).toFunctor.map hsr_t)
      change fs.left.hom.app (Opposite.op T)
          (fr.left.hom.app (Opposite.op T)
            (pt mW.1.left.obj ((mW.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj x))) =
        pt mU.1.left.obj ((mU.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
          ((t.left.app ⟨Opposite.op T⟩).toFunctor.obj x))
      rw [hr_pt, hs_pt, ← hcomm_pt]
    rcases mW.2.2.2.2.2.2.2.1.1 mU.1.left (t.left.vcomp mU.2.1.left) with ⟨f0, -, huniq⟩
    exact (huniq ft.left ⟨mod_t⟩).trans (huniq (fr.left ≫ fs.left) hmod_comp).symm
  have hCW_geo := representedCommonOpen_geometry mW.1.left.obj mW.1.left.obj (Iso.refl _)
    Ar At jAr jAt hjArOpen hjAtOpen hjArDense hjAtDense
  have hCV_geo := representedCommonOpen_geometry mV.1.left.obj mV.1.left.obj (Iso.refl _)
    Br As jBr jAs hjBrOpen hjAsOpen hjBrDense hjAsDense
  have hCU_geo := representedCommonOpen_geometry mU.1.left.obj mU.1.left.obj (Iso.refl _)
    Bs Bt jBs jBt hjBsOpen hjBtOpen hjBsDense hjBtDense
  let CW : Scheme.{u} := hjAtOpen.rep.pullback (jAr ≫ (Iso.refl _).hom)
  let wr : CW ⟶ Ar := hjAtOpen.rep.snd (jAr ≫ (Iso.refl _).hom)
  let wt : CW ⟶ At := hjAtOpen.rep.fst' (jAr ≫ (Iso.refl _).hom)
  let CV : Scheme.{u} := hjAsOpen.rep.pullback (jBr ≫ (Iso.refl _).hom)
  let vr : CV ⟶ Br := hjAsOpen.rep.snd (jBr ≫ (Iso.refl _).hom)
  let vs : CV ⟶ As := hjAsOpen.rep.fst' (jBr ≫ (Iso.refl _).hom)
  let CU : Scheme.{u} := hjBtOpen.rep.pullback (jBs ≫ (Iso.refl _).hom)
  let us : CU ⟶ Bs := hjBtOpen.rep.snd (jBs ≫ (Iso.refl _).hom)
  let ut : CU ⟶ Bt := hjBtOpen.rep.fst' (jBs ≫ (Iso.refl _).hom)
  have : IsOpenImmersion wr := hjAtOpen.property_snd (jAr ≫ (Iso.refl _).hom)
  have : IsOpenImmersion wt := hCW_geo.1
  have : Nonempty CW := hCW_geo.2.1.nonempty
  have : AlgebraicGeometry.IsIntegral CW := isIntegral_of_isOpenImmersion wr
  have : IsDominant wr := ⟨hCW_geo.2.1⟩
  have : IsDominant wt := ⟨hCW_geo.2.2⟩
  have : IsOpenImmersion vr := hjAsOpen.property_snd (jBr ≫ (Iso.refl _).hom)
  have : IsOpenImmersion vs := hCV_geo.1
  have : Nonempty CV := hCV_geo.2.1.nonempty
  have : AlgebraicGeometry.IsIntegral CV := isIntegral_of_isOpenImmersion vr
  have : IsDominant vr := ⟨hCV_geo.2.1⟩
  have : IsDominant vs := ⟨hCV_geo.2.2⟩
  have : IsOpenImmersion us := hjBtOpen.property_snd (jBs ≫ (Iso.refl _).hom)
  have : IsOpenImmersion ut := hCU_geo.1
  have : Nonempty CU := hCU_geo.2.1.nonempty
  have : AlgebraicGeometry.IsIntegral CU := isIntegral_of_isOpenImmersion us
  have : IsDominant us := ⟨hCU_geo.2.1⟩
  have : IsDominant ut := ⟨hCU_geo.2.2⟩
  have hCW_w : yoneda.map wt ≫ jAt = yoneda.map wr ≫ jAr := by
    simpa [wt, wr, hjAtOpen.rep.map_fst'] using hjAtOpen.rep.w (jAr ≫ (Iso.refl _).hom)
  have hCV_w : yoneda.map vs ≫ jAs = yoneda.map vr ≫ jBr := by
    simpa [vs, vr, hjAsOpen.rep.map_fst'] using hjAsOpen.rep.w (jBr ≫ (Iso.refl _).hom)
  have hCU_w : yoneda.map ut ≫ jBt = yoneda.map us ≫ jBs := by
    simpa [ut, us, hjBtOpen.rep.map_fst'] using hjBtOpen.rep.w (jBs ≫ (Iso.refl _).hom)
  have pullback_open_dom : ∀ {P Q R : Scheme.{u}} [AlgebraicGeometry.IsIntegral P] [AlgebraicGeometry.IsIntegral Q] [AlgebraicGeometry.IsIntegral R]
      (f : P ⟶ Q) (j : R ⟶ Q) [IsDominant f] [IsOpenImmersion j] [IsDominant j],
      ∃ (S : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral S) (p₁ : S ⟶ P) (p₂ : S ⟶ R),
        IsOpenImmersion p₁ ∧ IsDominant p₁ ∧ IsDominant p₂ ∧ p₂ ≫ j = p₁ ≫ f := by
    intro P Q R _ _ _ f j _ _ _
    let S := Limits.pullback f j
    let p₁ : S ⟶ P := Limits.pullback.fst f j
    let p₂ : S ⟶ R := Limits.pullback.snd f j
    have : IsOpenImmersion p₁ := inferInstance
    have hpt : f (genericPoint P) = j (genericPoint R) :=
      f.genericPoint_eq_of_isDominant.trans j.genericPoint_eq_of_isDominant.symm
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j)
      (genericPoint P) (genericPoint R) hpt
    have : Nonempty S := ⟨z⟩
    have : AlgebraicGeometry.IsIntegral S := isIntegral_of_isOpenImmersion p₁
    have hp₁_dom : IsDominant p₁ :=
      ⟨p₁.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty p₁)⟩
    have hp₂_gp : p₂ (genericPoint S) = genericPoint R := by
      apply j.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply p₂ j, ← Limits.pullback.condition, Scheme.Hom.comp_apply p₁ f,
        p₁.genericPoint_eq_of_isDominant, f.genericPoint_eq_of_isDominant,
        j.genericPoint_eq_of_isDominant]
    have hp₂_dom : IsDominant p₂ := by
      refine ⟨?_⟩
      rw [DenseRange, dense_iff_closure_eq]
      have hsub : ({genericPoint R} : Set R) ⊆ Set.range p₂ := by
        rintro _ rfl
        exact ⟨genericPoint S, hp₂_gp⟩
      have hcl : closure ({genericPoint R} : Set R) = Set.univ := genericPoint_spec R
      exact Set.eq_univ_of_univ_subset (hcl ▸ closure_mono hsub)
    exact ⟨S, inferInstance, p₁, p₂, inferInstance, hp₁_dom, hp₂_dom, Limits.pullback.condition.symm⟩
  obtain ⟨CV', hCV'_int, iV, gs', hiV_open, hiV_dom, hgs'_dom, hgs'_comm⟩ :=
    pullback_open_dom (vs ≫ gs) us
  obtain ⟨D, hD_int, iW, gr', hiW_open, hiW_dom, hgr'_dom, hgr'_comm⟩ :=
    pullback_open_dom (wr ≫ gr) (iV ≫ vr)
  have hD_comm : iW ≫ wt ≫ gt = gr' ≫ gs' ≫ ut := by
    have : Mono jBt := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjBtOpen
      intro _ _ _ _
      infer_instance
    apply yoneda.map_injective
    apply (cancel_mono jBt).mp
    have hft_hom : ft.left.hom = fr.left.hom ≫ fs.left.hom := congrArg (·.hom) hft_eq
    calc yoneda.map (iW ≫ wt ≫ gt) ≫ jBt
        = yoneda.map iW ≫ yoneda.map wt ≫ (yoneda.map gt ≫ jBt) := by
            simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map iW ≫ (yoneda.map wt ≫ jAt) ≫ fr.left.hom ≫ fs.left.hom := by
            rw [hsq_t, hft_hom]; simp only [Category.assoc]
      _ = yoneda.map iW ≫ yoneda.map wr ≫ (jAr ≫ fr.left.hom) ≫ fs.left.hom := by
            rw [hCW_w]; simp only [Category.assoc]
      _ = yoneda.map (iW ≫ wr ≫ gr) ≫ jBr ≫ fs.left.hom := by
            rw [← hsq_r]; simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map (gr' ≫ iV ≫ vr) ≫ jBr ≫ fs.left.hom := by
            rw [← hgr'_comm]
      _ = yoneda.map gr' ≫ yoneda.map iV ≫ (yoneda.map vr ≫ jBr) ≫ fs.left.hom := by
            simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map gr' ≫ yoneda.map iV ≫ yoneda.map vs ≫ (jAs ≫ fs.left.hom) := by
            rw [← hCV_w]; simp only [Category.assoc]
      _ = yoneda.map gr' ≫ yoneda.map (iV ≫ vs ≫ gs) ≫ jBs := by
            rw [← hsq_s]; simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map gr' ≫ yoneda.map (gs' ≫ us) ≫ jBs := by
            rw [← hgs'_comm]
      _ = yoneda.map gr' ≫ yoneda.map gs' ≫ (yoneda.map us ≫ jBs) := by
            simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map gr' ≫ yoneda.map gs' ≫ yoneda.map ut ≫ jBt := by
            rw [← hCU_w]
      _ = yoneda.map (gr' ≫ gs' ≫ ut) ≫ jBt := by
            simp only [Functor.map_comp, Category.assoc]
  have finrank_eq_of_square : ∀ {P₁ Q₁ P₂ Q₂ : Scheme.{u}}
      [AlgebraicGeometry.IsIntegral P₁] [AlgebraicGeometry.IsIntegral Q₁] [AlgebraicGeometry.IsIntegral P₂] [AlgebraicGeometry.IsIntegral Q₂]
      (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (eP : P₂ ⟶ P₁) (eQ : Q₂ ⟶ Q₁)
      [IsDominant f₁] [IsDominant f₂] [IsOpenImmersion eP] [IsDominant eP]
      [IsOpenImmersion eQ] [IsDominant eQ]
      (hsq : f₂ ≫ eQ = eP ≫ f₁),
      (letI : Algebra Q₁.functionField P₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra;
        Module.finrank Q₁.functionField P₁.functionField) =
      (letI : Algebra Q₂.functionField P₂.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra;
        Module.finrank Q₂.functionField P₂.functionField) := by
    intro P₁ Q₁ P₂ Q₂ _ _ _ _ f₁ f₂ eP eQ _ _ _ _ _ _ hsq
    let : Algebra Q₁.functionField P₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra
    let : Algebra Q₂.functionField P₂.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra
    let σQ : Q₁.functionField ≃+* Q₂.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eQ)).commRingCatIsoToRingEquiv
    let σP : P₁.functionField ≃+* P₂.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eP)).commRingCatIsoToRingEquiv
    have hcomm_ff : ∀ x : Q₁.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) (σQ x) = σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ x) := by
      intro x
      have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap (f₂ ≫ eQ) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (eP ≫ f₁)) := by
        simp only [hsq]
      rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
      exact congrArg (fun φ : Q₁.functionField ⟶ P₂.functionField => φ x) hff
    have : RingHomInvPair σQ.toRingHom σQ.symm.toRingHom :=
      ⟨RingHom.ext fun x => σQ.symm_apply_apply x, RingHom.ext fun x => σQ.apply_symm_apply x⟩
    have : RingHomInvPair σQ.symm.toRingHom σQ.toRingHom :=
      ⟨RingHom.ext fun x => σQ.apply_symm_apply x, RingHom.ext fun x => σQ.symm_apply_apply x⟩
    let eLin : P₁.functionField ≃ₛₗ[σQ.toRingHom] P₂.functionField :=
      { toFun := σP
        invFun := σP.symm
        left_inv := σP.left_inv
        right_inv := σP.right_inv
        map_add' := σP.map_add
        map_smul' := fun r x => by
          change σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ r * x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) (σQ r) * σP x
          rw [map_mul, hcomm_ff] }
    exact eLin.finrank_eqₛₗ
  have hb' : b = (letI : Algebra CU.functionField CV'.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap gs').hom.toAlgebra;
      Module.finrank CU.functionField CV'.functionField) :=
    hdeg_s.symm.trans (finrank_eq_of_square gs gs' (iV ≫ vs) us hgs'_comm)
  have ha' : a = (letI : Algebra CV'.functionField D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap gr').hom.toAlgebra;
      Module.finrank CV'.functionField D.functionField) :=
    hdeg_r.symm.trans (finrank_eq_of_square gr gr' (iW ≫ wr) (iV ≫ vr) hgr'_comm)
  have hc' : c = (letI : Algebra CU.functionField D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (gr' ≫ gs')).hom.toAlgebra;
      Module.finrank CU.functionField D.functionField) :=
    hdeg_t.symm.trans (finrank_eq_of_square gt (gr' ≫ gs') (iW ≫ wt) ut
      (by simpa [Category.assoc] using hD_comm.symm))
  let : Algebra CU.functionField CV'.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap gs').hom.toAlgebra
  let : Algebra CV'.functionField D.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap gr').hom.toAlgebra
  let : Algebra CU.functionField D.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap (gr' ≫ gs')).hom.toAlgebra
  have : IsScalarTower CU.functionField CV'.functionField D.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change (AlgebraicGeometry.Scheme.Hom.functionFieldMap (gr' ≫ gs')) x = (AlgebraicGeometry.Scheme.Hom.functionFieldMap gr') (AlgebraicGeometry.Scheme.Hom.functionFieldMap gs' x)
      rw [Scheme.Hom.functionFieldMap_comp]
      rfl
  rw [hc', hb', ha', Nat.mul_comm]
  by_cases hKL : FiniteDimensional CU.functionField CV'.functionField
  · by_cases hLM : FiniteDimensional CV'.functionField D.functionField
    · exact (Module.finrank_mul_finrank CU.functionField CV'.functionField D.functionField).symm
    · have hKM : ¬ FiniteDimensional CU.functionField D.functionField :=
        fun _ => hLM (FiniteDimensional.right CU.functionField CV'.functionField D.functionField)
      rw [Module.finrank_of_not_finite hKM, Module.finrank_of_not_finite hLM, mul_zero]
  · have hKM : ¬ FiniteDimensional CU.functionField D.functionField :=
      fun _ => hKL (FiniteDimensional.left CU.functionField CV'.functionField D.functionField)
    rw [Module.finrank_of_not_finite hKM, Module.finrank_of_not_finite hKL, zero_mul]

end HodgeAtoms.Stack
