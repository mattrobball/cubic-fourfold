module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import TauCeti.LinearAlgebra.Basis.Semilinear
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry

/-!
# The coarse degree does not depend on the chosen opens
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `q, q' : W ⟶ V` be morphisms over a field `k` of integral closed substacks whose composites
with the inclusion of `V` are isomorphic. If `q` has coarse degree `d` and `q'` has coarse degree
`d'`, then `d = d'`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique"]
theorem HasCoarseDegree.unique {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y}
    {q q' : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)} {d d' : ℕ}
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from q'.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)))
    (hq : HasCoarseDegree W V q d) (hq' : HasCoarseDegree W V q' d') : d = d' := by
  let mW := selectedCoarseDenseAffineOpen X W
  let mV := selectedCoarseDenseAffineOpen Y V
  obtain ⟨A, B, g, hAInt, hBInt, hgDom, f, jA, jB, hfDense, ⟨modq⟩,
    hAAff, hANe, hBAff, hBNe, hjAOpen, hjADense, hjBOpen, hjBDense, hsq, hdeg⟩ := hq
  obtain ⟨A', B', g', hA'Int, hB'Int, hg'Dom, f', jA', jB', hf'Dense, ⟨modq'⟩,
    hA'Aff, hA'Ne, hB'Aff, hB'Ne, hjA'Open, hjA'Dense, hjB'Open, hjB'Dense, hsq', hdeg'⟩ := hq'
  have hff_eq : f.left = f'.left := by
    obtain ⟨e⟩ := hcomm
    have equalHom (T : Scheme.{u})
        (p q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} mV.1.left.obj).obj ⟨Opposite.op T⟩) (u v : p ⟶ q₂) :
        u = v := Subsingleton.elim u v
    have hmod_comp : Nonempty (Pseudofunctor.StrongTrans.Modification
        (mW.2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom f'.left.hom))
        (q.left.vcomp mV.2.1.left)) := by
      refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                  { app := fun x => homOfEq mV.1.left.obj ?_
                    naturality := fun _ _ _ => equalHom T _ _ _ _ }
                naturality := fun {a b} f => by
                  rcases b with ⟨⟨T⟩⟩
                  ext x
                  exact equalHom T _ _ _ _ }⟩
      have hq'_pt : f'.left.hom.app (Opposite.op T)
            (pt mW.1.left.obj ((mW.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
          pt mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((q'.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
        hom_eq mV.1.left.obj ((modq'.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hq_q' : (q.left.app ⟨Opposite.op T⟩).toFunctor.obj x ⟶
          (q'.left.app ⟨Opposite.op T⟩).toFunctor.obj x :=
        CategoryTheory.ObjectProperty.homMk ((e.hom.as.app ⟨Opposite.op T⟩).toNatTrans.app x)
      have hcomm_pt : pt mV.1.left.obj
            ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
              ((q.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
          pt mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
            ((q'.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
        hom_eq mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.map hq_q')
      change f'.left.hom.app (Opposite.op T)
          (pt mW.1.left.obj ((mW.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
        pt mV.1.left.obj ((mV.2.1.left.app ⟨Opposite.op T⟩).toFunctor.obj
          ((q.left.app ⟨Opposite.op T⟩).toFunctor.obj x))
      rw [hq'_pt, ← hcomm_pt]
    rcases mW.2.2.2.2.2.2.2.1.1 mV.1.left (q.left.vcomp mV.2.1.left) with ⟨f0, -, huniq⟩
    exact (huniq f.left ⟨modq⟩).trans (huniq f'.left hmod_comp).symm
  have hCW_geo := representedCommonOpen_geometry mW.1.left.obj mW.1.left.obj (Iso.refl _)
    A A' jA jA' hjAOpen hjA'Open hjADense hjA'Dense
  have hCU_geo := representedCommonOpen_geometry mV.1.left.obj mV.1.left.obj (Iso.refl _)
    B B' jB jB' hjBOpen hjB'Open hjBDense hjB'Dense
  let CW : Scheme.{u} := hjA'Open.rep.pullback (jA ≫ (Iso.refl _).hom)
  let wr : CW ⟶ A := hjA'Open.rep.snd (jA ≫ (Iso.refl _).hom)
  let wt : CW ⟶ A' := hjA'Open.rep.fst' (jA ≫ (Iso.refl _).hom)
  let CU : Scheme.{u} := hjB'Open.rep.pullback (jB ≫ (Iso.refl _).hom)
  let us : CU ⟶ B := hjB'Open.rep.snd (jB ≫ (Iso.refl _).hom)
  let ut : CU ⟶ B' := hjB'Open.rep.fst' (jB ≫ (Iso.refl _).hom)
  have : IsOpenImmersion wr := hjA'Open.property_snd (jA ≫ (Iso.refl _).hom)
  have : IsOpenImmersion wt := hCW_geo.1
  have : Nonempty CW := hCW_geo.2.1.nonempty
  have : AlgebraicGeometry.IsIntegral CW := isIntegral_of_isOpenImmersion wr
  have : IsDominant wr := ⟨hCW_geo.2.1⟩
  have : IsDominant wt := ⟨hCW_geo.2.2⟩
  have : IsOpenImmersion us := hjB'Open.property_snd (jB ≫ (Iso.refl _).hom)
  have : IsOpenImmersion ut := hCU_geo.1
  have : Nonempty CU := hCU_geo.2.1.nonempty
  have : AlgebraicGeometry.IsIntegral CU := isIntegral_of_isOpenImmersion us
  have : IsDominant us := ⟨hCU_geo.2.1⟩
  have : IsDominant ut := ⟨hCU_geo.2.2⟩
  have hCW_w : yoneda.map wt ≫ jA' = yoneda.map wr ≫ jA := by
    simpa [wt, wr, hjA'Open.rep.map_fst'] using hjA'Open.rep.w (jA ≫ (Iso.refl _).hom)
  have hCU_w : yoneda.map ut ≫ jB' = yoneda.map us ≫ jB := by
    simpa [ut, us, hjB'Open.rep.map_fst'] using hjB'Open.rep.w (jB ≫ (Iso.refl _).hom)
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
  obtain ⟨D, hDInt, hD, iD, hiD_open, hiD_dom, hiD_dom₂, hDcond⟩ := pullback_open_dom (wr ≫ g) us
  have hD_comm : iD ≫ ut = (hD ≫ wt) ≫ g' := by
    have : Mono jB' := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjB'Open
      intro _ _ _ _
      infer_instance
    apply yoneda.map_injective
    apply (cancel_mono jB').mp
    have hff_hom : f.left.hom = f'.left.hom := congrArg (·.hom) hff_eq
    calc yoneda.map (iD ≫ ut) ≫ jB'
        = yoneda.map iD ≫ (yoneda.map ut ≫ jB') := by
            simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map iD ≫ (yoneda.map us ≫ jB) := by rw [hCU_w]
      _ = (yoneda.map iD ≫ yoneda.map us) ≫ jB := by simp only [Category.assoc]
      _ = (yoneda.map hD ≫ yoneda.map (wr ≫ g)) ≫ jB := by
            rw [← Functor.map_comp, hDcond, Functor.map_comp]
      _ = yoneda.map hD ≫ (yoneda.map wr ≫ (yoneda.map g ≫ jB)) := by
            simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map hD ≫ (yoneda.map wr ≫ (jA ≫ f.left.hom)) := by rw [hsq]
      _ = yoneda.map hD ≫ ((yoneda.map wr ≫ jA) ≫ f.left.hom) := by
            simp only [Category.assoc]
      _ = yoneda.map hD ≫ ((yoneda.map wt ≫ jA') ≫ f.left.hom) := by
            rw [← hCW_w]
      _ = yoneda.map hD ≫ ((yoneda.map wt ≫ jA') ≫ f'.left.hom) := by rw [hff_hom]
      _ = yoneda.map hD ≫ (yoneda.map wt ≫ (jA' ≫ f'.left.hom)) := by
            simp only [Category.assoc]
      _ = yoneda.map hD ≫ (yoneda.map wt ≫ (yoneda.map g' ≫ jB')) := by rw [← hsq']
      _ = yoneda.map ((hD ≫ wt) ≫ g') ≫ jB' := by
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
  have hd : d = (letI : Algebra CU.functionField D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap iD).hom.toAlgebra;
      Module.finrank CU.functionField D.functionField) :=
    hdeg.symm.trans (finrank_eq_of_square g iD (hD ≫ wr) us
      (by simpa [Category.assoc] using hDcond))
  have hd' : d' = (letI : Algebra CU.functionField D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap iD).hom.toAlgebra;
      Module.finrank CU.functionField D.functionField) :=
    hdeg'.symm.trans (finrank_eq_of_square g' iD (hD ≫ wt) ut hD_comm)
  exact hd.trans hd'.symm

end HodgeAtoms.Stack
