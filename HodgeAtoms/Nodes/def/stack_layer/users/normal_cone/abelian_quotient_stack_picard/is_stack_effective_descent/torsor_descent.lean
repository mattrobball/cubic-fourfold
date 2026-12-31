module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# Torsor descent for quotient objects

A descended action satisfying freeness, local transitivity and local nonemptiness makes its carrier a torsor, with equivariant local isomorphisms to the given local torsors.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- From carrier data and a descended action with torsor properties, the carrier carries a torsor
structure with equivariant local isomorphisms to the local torsors. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.effective_descent.torsor_descent"]
theorem abelianQuotientStack_essSurj_torsorDescent
    {S : C} (R : Sieve S) (hR : R ∈ J S)
    (D : (abelianQuotientStack J A B d).DescentData
      (fun f : R.arrows.category => f.obj.hom))
    (carrier : Sheaf (J.over S) (Type w))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (D.obj f).torsor.sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (D.obj i₁).torsor.sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (D.obj i₂).torsor.sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : ((D.obj i₁).torsor.sheaf).obj.obj (op ((Over.map f₁).obj W))),
      (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
            (Multiplicative.ofAdd a) • p) =
        @HSMul.hSMul _ (((D.obj i₂).torsor.sheaf).obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
            (Multiplicative.ofAdd a))
          ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
          (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
          ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier))
    (act : ∀ W : Over S,
        (A.over S).obj.obj (op W) → carrier.obj.obj (op W) → carrier.obj.obj (op W))
    (hmap : ∀ {W W' : Over S} (g : W ⟶ W')
        (a : (A.over S).obj.obj (op W')) (p : carrier.obj.obj (op W')),
      carrier.obj.map g.op (act W' a p) =
        act W ((A.over S).obj.map g.op a) (carrier.obj.map g.op p))
    (hzero : ∀ (W : Over S) (p : carrier.obj.obj (op W)), act W 0 p = p)
    (hadd : ∀ (W : Over S) (a b : (A.over S).obj.obj (op W)) (p : carrier.obj.obj (op W)),
      act W (a + b) p = act W a (act W b p))
    (hequiv : ∀ (f : R.arrows.category) (W : Over f.obj.left)
        (a : (A.over f.obj.left).obj.obj (op W))
        (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
      (carrierIso f).hom.hom.app (op W) (act ((Over.map f.obj.hom).obj W) a p) =
        abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a) •
          (carrierIso f).hom.hom.app (op W) p)
    (hfree : ∀ (W : Over S) (a : (A.over S).obj.obj (op W))
        (p : carrier.obj.obj (op W)), act W a p = p → a = 0)
    (htrans : ∀ (W : Over S) (p q : carrier.obj.obj (op W)),
      ∃ T : Sieve W, T ∈ (J.over S) W ∧
        ∀ ⦃W' : Over S⦄ (g : W' ⟶ W), T g →
          ∃ a : (A.over S).obj.obj (op W'),
            act W' a (carrier.obj.map g.op p) = carrier.obj.map g.op q)
    (hnonempt : ∀ W : Over S,
      ∃ T : Sieve W, T ∈ (J.over S) W ∧
        ∀ ⦃W' : Over S⦄ (g : W' ⟶ W), T g →
          Nonempty (carrier.obj.obj (op W'))) :
    ∃ (P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over S)).obj (A.over S))),
    ∃ (hP : P.sheaf = carrier),
    (∀ (f : R.arrows.category),
      ∃ (μ : Torsor.pullback J A f.obj.hom P ≅ (D.obj f).torsor),
        μ.hom.hom =
          (J.overMapPullback (Type w) f.obj.hom).map (eqToHom hP) ≫ (carrierIso f).hom ∧
        ∀ (W : Over f.obj.left) (a : (A.over f.obj.left).obj.obj (op W))
          (p : (Torsor.pullback J A f.obj.hom P).sheaf.obj.obj (op W)),
          μ.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left)
              (op W) (Multiplicative.ofAdd a) • p) =
            abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
                (Multiplicative.ofAdd a) •
              μ.hom.hom.hom.app (op W) p) := by
  classical
  -- Follows TauCeti `CategoryTheory.Sheaf.torsorPseudofunctor.glueTorsor` (simple transitivity
  -- by gluing local differences in the sheaf of groups), on the given carrier.
  -- The action of the group sheaf underlying `A_S` on the carrier, read through `act`.
  let e : ∀ W : (Over S)ᵒᵖ, Multiplicative ((A.over S).obj.obj W) ≃*
      ((abelianSheafToGrpSheaf (J.over S)).obj (A.over S)).obj.obj W :=
    fun W => abelianSheafToGrpSheafObjEquiv (A.over S) W
  -- Two elements acting the same way on one section are equal (freeness).
  have act_inj : ∀ (W : Over S) (a b : (A.over S).obj.obj (op W)) (p : carrier.obj.obj (op W)),
      act W a p = act W b p → a = b := by
    intro W a b p h
    have h' : act W (a - b) (act W b p) = act W b p := by
      rw [← hadd, sub_add_cancel, h]
    exact sub_eq_zero.mp (hfree W _ _ h')
  let P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over S)).obj (A.over S)) :=
    { sheaf := carrier
      mulAction := fun W =>
        { smul := fun g p => act W.unop ((e W).symm g).toAdd p
          one_smul := fun p => by
            change act W.unop ((e W).symm 1).toAdd p = p
            rw [map_one, toAdd_one]
            exact hzero _ p
          mul_smul := fun g h p => by
            change act W.unop ((e W).symm (g * h)).toAdd p =
              act W.unop ((e W).symm g).toAdd (act W.unop ((e W).symm h).toAdd p)
            rw [map_mul, toAdd_mul]
            exact hadd _ _ _ p }
      map_smul := fun W W' g a p => by
        change carrier.obj.map g (act W.unop ((e W).symm a).toAdd p) =
          act W'.unop ((e W').symm
            (((abelianSheafToGrpSheaf (J.over S)).obj (A.over S)).obj.map g a)).toAdd
            (carrier.obj.map g p)
        exact hmap g.unop _ p
      coversTop := fun W => by
        obtain ⟨T, hT, hTne⟩ := hnonempt W
        refine (J.over S).superset_covering ?_ hT
        intro Z g hg
        exact ⟨⟨Z, hTne g hg⟩, ⟨𝟙 Z⟩⟩
      bijective := fun W => by
        constructor
        · rintro ⟨g, p⟩ ⟨g', p'⟩ h
          obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
          refine Prod.ext ?_ rfl
          exact (e W).symm.injective (Multiplicative.toAdd.injective (act_inj W.unop _ _ p h₁))
        · rintro ⟨q, p⟩
          -- Local transitivity gives local differences; freeness makes them compatible,
          -- and they glue in the sheaf `A_S`.
          obtain ⟨T, hT, hTa⟩ := htrans W.unop p q
          have hA := ((sheafCompose (J.over S) (forget AddCommGrpCat.{w})).obj (A.over S)).property
          rw [isSheaf_iff_isSheaf_of_type] at hA
          have hC := carrier.property
          rw [isSheaf_iff_isSheaf_of_type] at hC
          let x : Presieve.FamilyOfElements ((A.over S).obj ⋙ forget AddCommGrpCat.{w})
              T.arrows := fun W' g hg => (hTa g hg).choose
          have hres : ∀ {Y Z : Over S} (g : Y ⟶ W.unop) (hg : T.arrows g) (h : Z ⟶ Y),
              act Z ((A.over S).obj.map h.op (x g hg)) (carrier.obj.map (h ≫ g).op p) =
                carrier.obj.map (h ≫ g).op q := by
            intro Y Z g hg h
            have e₁ : act Y (x g hg) (carrier.obj.map g.op p) = carrier.obj.map g.op q :=
              (hTa g hg).choose_spec
            have hp : carrier.obj.map (h ≫ g).op p = carrier.obj.map h.op (carrier.obj.map g.op p) := by
              simp only [op_comp, Functor.map_comp]; rfl
            have hq : carrier.obj.map (h ≫ g).op q = carrier.obj.map h.op (carrier.obj.map g.op q) := by
              simp only [op_comp, Functor.map_comp]; rfl
            rw [hp, hq, ← e₁]
            exact (hmap h _ _).symm
          have hx : x.Compatible := by
            intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hg₁ hg₂ hcomm
            apply act_inj Z _ _ (carrier.obj.map (g₁ ≫ f₁).op p)
            have h₂ := hres f₂ hg₂ g₂
            rw [← hcomm] at h₂
            exact (hres f₁ hg₁ g₁).trans h₂.symm
          obtain ⟨t, ht, -⟩ := hA T hT x hx
          refine ⟨((e W) (Multiplicative.ofAdd t), p), Prod.ext ?_ rfl⟩
          change act W.unop ((e W).symm ((e W) (Multiplicative.ofAdd t))).toAdd p = q
          rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
          apply (hC T hT).isSeparatedFor.ext
          intro Y g hg
          have htg : (A.over S).obj.map g.op t = x g hg := ht g hg
          rw [hmap, htg]
          exact (hTa g hg).choose_spec }
  have heq : ∀ (f : R.arrows.category) (U : (Over f.obj.left)ᵒᵖ)
      (g : ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)).obj.obj U)
      (p : (Torsor.pullback J A f.obj.hom P).sheaf.obj.obj U),
      (carrierIso f).hom.hom.app U (g • p) = g • (carrierIso f).hom.hom.app U p := by
    intro f U g p
    exact hequiv f U.unop _ p
  refine ⟨P, rfl,
    fun f => ⟨Sheaf.Torsor.isoMk (P := Torsor.pullback J A f.obj.hom P) (carrierIso f) (heq f),
      by
        simp only [eqToHom_refl]
        exact Sheaf.Torsor.isoMk_hom_hom _ _, fun W a p =>
        (Sheaf.Torsor.isoMk (P := Torsor.pullback J A f.obj.hom P) (carrierIso f)
          (heq f)).hom.map_smul (op W) _ p⟩⟩

end HodgeAtoms.Stack
