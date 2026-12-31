module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import Mathlib.CategoryTheory.Sites.Sheaf
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (LocalTrivializations)

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false

/-- Gluing sheaves of modules from local sheaves on a family of objects of a small site with
compatible transition isomorphisms on overlaps. No pullbacks or binary products in the site are
assumed. -/
theorem sheafOfModules_glue_of_cocycle
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {ι : Type w} (U : ι → C)
    (M : ∀ i : ι, SheafOfModules.{w} (R.over (U i)))
    (t : ∀ (i j : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j),
      (M i).val.obj (op (Over.mk fi)) ≅ (M j).val.obj (op (Over.mk fj)))
    (t_nat : ∀ (i j : ι) {W' W : C} (h : W' ⟶ W) (fi : W ⟶ U i) (fj : W ⟶ U j)
      (x : (M i).val.obj (op (Over.mk fi))),
      (t i j (h ≫ fi) (h ≫ fj)).hom.hom
        (((M i).val.map (Over.homMk h rfl : Over.mk (h ≫ fi) ⟶ Over.mk fi).op).hom x) =
      ((M j).val.map (Over.homMk h rfl : Over.mk (h ≫ fj) ⟶ Over.mk fj).op).hom
        ((t i j fi fj).hom.hom x))
    (t_id : ∀ (i : ι) {W : C} (fi : W ⟶ U i), (t i i fi fi).hom = 𝟙 _)
    (t_comp : ∀ (i j k : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j) (fk : W ⟶ U k),
      (t i j fi fj).hom ≫ (t j k fj fk).hom = (t i k fi fk).hom) :
    ∃ (L : SheafOfModules.{w} R) (Φ : ∀ i : ι, L.over (U i) ≅ M i),
      ∀ (i j : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j) (x : L.val.obj (op W)),
        (t i j fi fj).hom.hom (((Φ i).hom.val.app (op (Over.mk fi))).hom x) =
          ((Φ j).hom.val.app (op (Over.mk fj))).hom x := by
  classical
  let homOver {i : ι} {Z' Z : C} (h : Z' ⟶ Z) (fi : Z ⟶ U i) :
      Over.mk (h ≫ fi) ⟶ Over.mk fi :=
    Over.homMk h rfl
  let smulOver {i : ι} {Z : C} {fi : Z ⟶ U i}
      (r : R.obj.obj (op Z)) (m : (M i).val.obj (op (Over.mk fi))) :
      (M i).val.obj (op (Over.mk fi)) :=
    let r' : (R.over (U i)).obj.obj (op (Over.mk fi)) := r
    r' • m
  have hM_id : ∀ (i : ι) (V : Over (U i)) (x : (M i).val.obj (op V)),
      ((M i).val.map (𝟙 V).op).hom x = x := fun i V x => by
    have h := ConcreteCategory.congr_hom ((M i).val.presheaf.map_id (op V)) x
    exact h
  have hM_comp : ∀ (i : ι) {V₁ V₂ V₃ : Over (U i)} (a : V₁ ⟶ V₂) (b : V₂ ⟶ V₃)
      (x : (M i).val.obj (op V₃)),
      ((M i).val.map a.op).hom (((M i).val.map b.op).hom x) =
        ((M i).val.map (a ≫ b).op).hom x :=
    fun i {_ _ _} a b x => by
      have h := ConcreteCategory.congr_hom ((M i).val.presheaf.map_comp b.op a.op) x
      exact h.symm
  -- Ambient `R(W)`-module of all indexed tuples on morphisms `Z ⟶ W` and `Z ⟶ U i`.
  let Amb (W : C) : Type w :=
    ∀ (i : ι) (Z : C) (_g : Z ⟶ W) (fi : Z ⟶ U i), (M i).val.obj (op (Over.mk fi))
  let _instAdd (W : C) : AddCommGroup (Amb W) := Pi.addCommGroup
  let _instMod (W : C) : Module (R.obj.obj (op W)) (Amb W) :=
    { smul := fun r s i Z g fi => smulOver (R.obj.map g.op r) (s i Z g fi)
      one_smul := fun s => by
        funext i Z g fi
        change smulOver (R.obj.map g.op 1) (s i Z g fi) = s i Z g fi
        dsimp only [smulOver]
        rw [map_one]
        exact one_smul ((R.over (U i)).obj.obj (op (Over.mk fi))) (s i Z g fi)
      mul_smul := fun r₁ r₂ s => by
        funext i Z g fi
        change smulOver (R.obj.map g.op (r₁ * r₂)) (s i Z g fi) =
          smulOver (R.obj.map g.op r₁) (smulOver (R.obj.map g.op r₂) (s i Z g fi))
        dsimp only [smulOver]
        rw [map_mul]
        let a₁ : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r₁
        let a₂ : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r₂
        exact mul_smul a₁ a₂ (s i Z g fi)
      smul_zero := fun r => by
        funext i Z g fi
        change smulOver (R.obj.map g.op r) (0 : (M i).val.obj (op (Over.mk fi))) = 0
        dsimp only [smulOver]
        let a : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r
        exact smul_zero a
      smul_add := fun r s₁ s₂ => by
        funext i Z g fi
        change smulOver (R.obj.map g.op r) (s₁ i Z g fi + s₂ i Z g fi) =
          smulOver (R.obj.map g.op r) (s₁ i Z g fi) + smulOver (R.obj.map g.op r) (s₂ i Z g fi)
        dsimp only [smulOver]
        let a : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r
        exact smul_add a (s₁ i Z g fi) (s₂ i Z g fi)
      add_smul := fun r₁ r₂ s => by
        funext i Z g fi
        change smulOver (R.obj.map g.op (r₁ + r₂)) (s i Z g fi) =
          smulOver (R.obj.map g.op r₁) (s i Z g fi) + smulOver (R.obj.map g.op r₂) (s i Z g fi)
        dsimp only [smulOver]
        rw [map_add]
        let a₁ : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r₁
        let a₂ : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r₂
        exact add_smul a₁ a₂ (s i Z g fi)
      zero_smul := fun s => by
        funext i Z g fi
        change smulOver (R.obj.map g.op 0) (s i Z g fi) = 0
        dsimp only [smulOver]
        rw [map_zero]
        exact zero_smul ((R.over (U i)).obj.obj (op (Over.mk fi))) (s i Z g fi) }
  -- Compatibility predicate cutting out the glued `R(W)`-submodule.
  let IsCompat (W : C) (s : Amb W) : Prop :=
    (∀ (i : ι) (Z' Z : C) (h : Z' ⟶ Z) (g : Z ⟶ W) (fi : Z ⟶ U i),
      ((M i).val.map (homOver h fi).op).hom (s i Z g fi) = s i Z' (h ≫ g) (h ≫ fi)) ∧
    (∀ (i j : ι) (Z : C) (g : Z ⟶ W) (fi : Z ⟶ U i) (fj : Z ⟶ U j),
      (t i j fi fj).hom.hom (s i Z g fi) = s j Z g fj)
  let Sub (W : C) : Submodule (R.obj.obj (op W)) (Amb W) :=
    { carrier := { s | IsCompat W s }
      zero_mem' := ⟨fun i Z' Z h g fi => map_zero ((M i).val.map (homOver h fi).op).hom,
        fun i j Z g fi fj => map_zero (t i j fi fj).hom.hom⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun i Z' Z h g fi => by
          change ((M i).val.map (homOver h fi).op).hom (a i Z g fi + b i Z g fi) =
            a i Z' (h ≫ g) (h ≫ fi) + b i Z' (h ≫ g) (h ≫ fi)
          rw [map_add, ha.1, hb.1],
         fun i j Z g fi fj => by
          change (t i j fi fj).hom.hom (a i Z g fi + b i Z g fi) = a j Z g fj + b j Z g fj
          rw [map_add, ha.2, hb.2]⟩
      smul_mem' := fun r {s} hs =>
        ⟨fun i Z' Z h g fi => by
          let a : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r
          have hsmul := ((M i).val.map (homOver h fi).op).hom.map_smul a (s i Z g fi)
          change ((M i).val.map (homOver h fi).op).hom (a • s i Z g fi) =
            smulOver (R.obj.map (h ≫ g).op r) (s i Z' (h ≫ g) (h ≫ fi))
          rw [hsmul, hs.1]
          change smulOver (R.obj.map h.op (R.obj.map g.op r)) (s i Z' (h ≫ g) (h ≫ fi)) = _
          rw [op_comp, R.obj.map_comp]
          rfl,
         fun i j Z g fi fj => by
          let a : (R.over (U i)).obj.obj (op (Over.mk fi)) := R.obj.map g.op r
          have hsmul := (t i j fi fj).hom.hom.map_smul a (s i Z g fi)
          change (t i j fi fj).hom.hom (a • s i Z g fi) =
            smulOver (R.obj.map g.op r) (s j Z g fj)
          rw [hsmul, hs.2]⟩ }
  -- Define the presheaf of modules `Lpre`.
  let resFun {W₁ W₂ : Cᵒᵖ} (k : W₁ ⟶ W₂) (s : Sub W₁.unop) : Sub W₂.unop :=
    ⟨fun i Z g fi => s.1 i Z (g ≫ k.unop) fi,
      ⟨fun i Z' Z h g fi => by
        have := s.2.1 i Z' Z h (g ≫ k.unop) fi
        simpa only [Category.assoc] using this,
       fun i j Z g fi fj => s.2.2 i j Z (g ≫ k.unop) fi fj⟩⟩
  let Lpre : PresheafOfModules.{w} R.obj :=
    { obj := fun W => ModuleCat.of (R.obj.obj W) (Sub W.unop)
      map := fun {W₁ W₂} k =>
        ModuleCat.ofHom
          (R := R.obj.obj W₁)
          (X := Sub W₁.unop)
          (Y := (ModuleCat.restrictScalars (R.obj.map k).hom).obj
            (ModuleCat.of (R.obj.obj W₂) (Sub W₂.unop)))
          { toFun := resFun k
            map_add' := fun _ _ => rfl
            map_smul' := fun r s => by
              apply Subtype.ext
              funext i Z g fi
              change smulOver (R.obj.map (g ≫ k.unop).op r) (s.1 i Z (g ≫ k.unop) fi) =
                smulOver (R.obj.map g.op (R.obj.map k r)) (s.1 i Z (g ≫ k.unop) fi)
              rw [op_comp, R.obj.map_comp]
              rfl }
      map_id := fun W => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply Subtype.ext
        funext i Z g fi
        change s.1 i Z (g ≫ 𝟙 W.unop) fi = s.1 i Z g fi
        rw [Category.comp_id]
      map_comp := fun {W₁ W₂ W₃} k₁ k₂ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply Subtype.ext
        funext i Z g fi
        change s.1 i Z (g ≫ k₂.unop ≫ k₁.unop) fi = s.1 i Z ((g ≫ k₂.unop) ≫ k₁.unop) fi
        rw [Category.assoc] }
  -- Prove `Lpre` is a `J`-sheaf.
  have hLsheaf : Presheaf.IsSheaf J Lpre.presheaf := by
    rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat.{w})]
    rw [isSheaf_iff_isSheaf_of_type]
    intro W S hS x hx
    have hMsheaf : ∀ (i : ι) (Z : C) (fi : Z ⟶ U i) (T : Sieve Z), T ∈ J Z →
        Presieve.IsSheafFor ((M i).val.presheaf ⋙ forget AddCommGrpCat.{w})
          (((Sieve.overEquiv (Over.mk fi)).symm T : Sieve (Over.mk fi)) : Presieve (Over.mk fi)) :=
      fun i Z fi T hT =>
        (isSheaf_iff_isSheaf_of_type _ _).mp
          ((Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat.{w})).mp (M i).isSheaf)
          ((Sieve.overEquiv (Over.mk fi)).symm T)
          (J.overEquiv_symm_mem_over (Over.mk fi) T hT)
    let isoMk {i : ι} (V : Over (U i)) (f : V.left ⟶ U i) (hf : f = V.hom) :
        V ≅ Over.mk f :=
      Over.isoMk (Iso.refl V.left) (by show 𝟙 V.left ≫ f = V.hom; rw [Category.id_comp, hf])
    have hcomp_glue : ∀ (i : ι) (Z : C) (g : Z ⟶ W) (fi : Z ⟶ U i),
        ∃! m : (M i).val.obj (op (Over.mk fi)),
          ∀ (Z' : C) (h : Z' ⟶ Z) (hh : S (h ≫ g)),
            ((M i).val.map (homOver h fi).op).hom m = (x (h ≫ g) hh).1 i Z' (𝟙 Z') (h ≫ fi) := by
      intro i Z g fi
      let T : Sieve Z := S.pullback g
      have hT : T ∈ J Z := J.pullback_stable g hS
      let T' : Sieve (Over.mk fi) := (Sieve.overEquiv (Over.mk fi)).symm T
      let y : Presieve.FamilyOfElements ((M i).val.presheaf ⋙ forget AddCommGrpCat.{w}) T'.arrows :=
        fun V a ha =>
          ((M i).val.map (isoMk V (a.left ≫ fi) a.w).hom.op).hom
            ((x (a.left ≫ g) ((Sieve.overEquiv_symm_iff T a).mp ha)).1 i V.left (𝟙 V.left)
              (a.left ≫ fi))
      have hy_homOver : ∀ (Z' : C) (h : Z' ⟶ Z) (hh : S (h ≫ g)),
          y (homOver h fi) ((Sieve.overEquiv_symm_iff T (homOver h fi)).mpr hh) =
            (x (h ≫ g) hh).1 i Z' (𝟙 Z') (h ≫ fi) := fun Z' h hh => by
        dsimp only [y]
        have hid : (isoMk (Over.mk (h ≫ fi)) (h ≫ fi) rfl).hom = 𝟙 (Over.mk (h ≫ fi)) := by
          ext; rfl
        change ((M i).val.map (isoMk (Over.mk (h ≫ fi)) (h ≫ fi) rfl).hom.op).hom _ = _
        rw [hid]
        exact hM_id i (Over.mk (h ≫ fi)) _
      have hy_compat : y.Compatible := by
        intro V₁ V₂ V₃ b₁ b₂ a₁ a₂ ha₁ ha₂ hcomm
        have hleft : b₁.left ≫ a₁.left = b₂.left ≫ a₂.left := congrArg CommaMorphism.left hcomm
        have hcomp_w : ∀ {V : Over (U i)} (a : V ⟶ Over.mk fi) (b : V₃ ⟶ V),
            b.left ≫ a.left ≫ fi = V₃.hom := fun {V} a b => by
          have ha_w : a.left ≫ fi = V.hom := a.w
          rw [ha_w, b.w]
        have hstep : ∀ {V : Over (U i)} (a : V ⟶ Over.mk fi) (ha : T'.arrows a)
            (b : V₃ ⟶ V),
            ((M i).val.map b.op).hom (y a ha) =
              ((M i).val.map (isoMk V₃ (b.left ≫ a.left ≫ fi) (hcomp_w a b)).hom.op).hom
                ((x ((b.left ≫ a.left) ≫ g)
                  (by rw [Category.assoc]; exact S.downward_closed ((Sieve.overEquiv_symm_iff T a).mp ha) b.left)).1
                  i V₃.left (𝟙 V₃.left) (b.left ≫ a.left ≫ fi)) := by
          intro V a ha b
          dsimp only [y]
          rw [hM_comp i b (isoMk V (a.left ≫ fi) a.w).hom]
          have hfac : b ≫ (isoMk V (a.left ≫ fi) a.w).hom =
              (isoMk V₃ (b.left ≫ a.left ≫ fi) (hcomp_w a b)).hom ≫
              homOver b.left (a.left ≫ fi) := by
            ext; simp [isoMk, homOver]
          rw [hfac, ← hM_comp i]
          congr 1
          have hnat := (x (a.left ≫ g) ((Sieve.overEquiv_symm_iff T a).mp ha)).2.1
            i V₃.left V.left b.left (𝟙 V.left) (a.left ≫ fi)
          rw [hnat, Category.comp_id]
          have hmem' : S ((b.left ≫ a.left) ≫ g) := by
            rw [Category.assoc]
            exact S.downward_closed ((Sieve.overEquiv_symm_iff T a).mp ha) b.left
          have hcomp := hx b.left (𝟙 V₃.left) ((Sieve.overEquiv_symm_iff T a).mp ha) hmem'
            (by rw [Category.id_comp, Category.assoc])
          have hcomp' := congrArg (fun s : Sub V₃.left => s.1 i V₃.left (𝟙 V₃.left) (b.left ≫ a.left ≫ fi)) hcomp
          change (x (a.left ≫ g) _).1 i V₃.left (𝟙 V₃.left ≫ b.left) (b.left ≫ a.left ≫ fi) =
            (x ((b.left ≫ a.left) ≫ g) hmem').1 i V₃.left (𝟙 V₃.left ≫ 𝟙 V₃.left) (b.left ≫ a.left ≫ fi) at hcomp'
          simpa only [Category.id_comp] using hcomp'
        have h1 := hstep a₁ ha₁ b₁
        have h2 := hstep a₂ ha₂ b₂
        change ((M i).val.map b₁.op).hom (y a₁ ha₁) = ((M i).val.map b₂.op).hom (y a₂ ha₂)
        rw [h1, h2]
        have hcongr : ∀ {k₁ k₂ : V₃.left ⟶ Z} (hk : k₁ = k₂)
            (f₁ f₂ : V₃.left ⟶ U i) (hf₁ : f₁ = k₁ ≫ fi) (hf₂ : f₂ = k₂ ≫ fi)
            (hw₁ : f₁ = V₃.hom) (hw₂ : f₂ = V₃.hom)
            (hS₁ : S (k₁ ≫ g)) (hS₂ : S (k₂ ≫ g)),
            ((M i).val.map (isoMk V₃ f₁ hw₁).hom.op).hom
              ((x (k₁ ≫ g) hS₁).1 i V₃.left (𝟙 V₃.left) f₁) =
            ((M i).val.map (isoMk V₃ f₂ hw₂).hom.op).hom
              ((x (k₂ ≫ g) hS₂).1 i V₃.left (𝟙 V₃.left) f₂) := by
          rintro k _ rfl _ _ rfl rfl _ _ _ _
          rfl
        exact hcongr hleft (b₁.left ≫ a₁.left ≫ fi) (b₂.left ≫ a₂.left ≫ fi)
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
          (hcomp_w a₁ b₁) (hcomp_w a₂ b₂)
          (by rw [Category.assoc]; exact S.downward_closed ((Sieve.overEquiv_symm_iff T a₁).mp ha₁) b₁.left)
          (by rw [Category.assoc]; exact S.downward_closed ((Sieve.overEquiv_symm_iff T a₂).mp ha₂) b₂.left)
      obtain ⟨m, hm, hm_uniq⟩ := hMsheaf i Z fi T hT y hy_compat
      refine ⟨m, fun Z' h hh => ?_, fun m' hm' => ?_⟩
      · have h1 := hm (homOver h fi) ((Sieve.overEquiv_symm_iff T (homOver h fi)).mpr hh)
        exact h1.trans (hy_homOver Z' h hh)
      · refine hm_uniq m' (fun V a ha => ?_)
        have hhh : S (a.left ≫ g) := (Sieve.overEquiv_symm_iff T a).mp ha
        have ha_fac : a = (isoMk V (a.left ≫ fi) a.w).hom ≫ homOver a.left fi := by
          ext; simp [isoMk, homOver]
        change ((M i).val.map a.op).hom m' = y a ha
        conv_lhs => rw [ha_fac]
        rw [← hM_comp i]
        change ((M i).val.map (isoMk V (a.left ≫ fi) a.w).hom.op).hom
            (((M i).val.map (homOver a.left fi).op).hom m') = y a ha
        rw [hm' V.left a.left hhh]
    let sRaw : Amb W := fun i Z g fi => (hcomp_glue i Z g fi).exists.choose
    have hsRaw : ∀ (i : ι) (Z : C) (g : Z ⟶ W) (fi : Z ⟶ U i) (Z' : C) (h : Z' ⟶ Z)
        (hh : S (h ≫ g)),
        ((M i).val.map (homOver h fi).op).hom (sRaw i Z g fi) =
          (x (h ≫ g) hh).1 i Z' (𝟙 Z') (h ≫ fi) :=
      fun i Z g fi => (hcomp_glue i Z g fi).exists.choose_spec
    have hsRaw_uniq : ∀ (i : ι) (Z : C) (g : Z ⟶ W) (fi : Z ⟶ U i)
        (m : (M i).val.obj (op (Over.mk fi))),
        (∀ (Z' : C) (h : Z' ⟶ Z) (hh : S (h ≫ g)),
          ((M i).val.map (homOver h fi).op).hom m = (x (h ≫ g) hh).1 i Z' (𝟙 Z') (h ≫ fi)) →
        m = sRaw i Z g fi :=
      fun i Z g fi m hm => (hcomp_glue i Z g fi).unique hm (hsRaw i Z g fi)
    have hsCompat : IsCompat W sRaw := by
      refine ⟨fun i Z' Z h g fi => ?_, fun i j Z g fi fj => ?_⟩
      · refine hsRaw_uniq i Z' (h ≫ g) (h ≫ fi)
          (((M i).val.map (homOver h fi).op).hom (sRaw i Z g fi)) ?_
        intro Z'' k hk
        rw [hM_comp i]
        have hcomp_hom : homOver k (h ≫ fi) ≫ homOver h fi =
            (isoMk (Over.mk (k ≫ h ≫ fi)) ((k ≫ h) ≫ fi) (Category.assoc k h fi)).hom ≫
              homOver (k ≫ h) fi := by
          ext; simp [isoMk, homOver]
        rw [hcomp_hom, ← hM_comp i]
        have hh' : S ((k ≫ h) ≫ g) := by simpa only [Category.assoc] using hk
        rw [hsRaw i Z g fi Z'' (k ≫ h) hh']
        have htr : ∀ {a₁ a₂ : Z'' ⟶ U i} {b₁ b₂ : Z'' ⟶ W} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (hb₁ : S b₁) (hb₂ : S b₂),
            ((M i).val.map (isoMk (Over.mk a₂) a₁ ha).hom.op).hom
              ((x b₁ hb₁).1 i Z'' (𝟙 Z'') a₁) = (x b₂ hb₂).1 i Z'' (𝟙 Z'') a₂ := by
          rintro a _ _ _ rfl rfl _ _
          have hid : (isoMk (Over.mk a) a rfl).hom = 𝟙 (Over.mk a) := by ext; rfl
          rw [hid]
          exact hM_id i (Over.mk a) _
        exact htr (Category.assoc k h fi) (Category.assoc k h g) hh' hk
      · refine hsRaw_uniq j Z g fj ((t i j fi fj).hom.hom (sRaw i Z g fi)) ?_
        intro Z' h hh
        rw [← t_nat i j h fi fj (sRaw i Z g fi), hsRaw i Z g fi Z' h hh]
        exact (x (h ≫ g) hh).2.2 i j Z' (𝟙 Z') (h ≫ fi) (h ≫ fj)
    let sGlued : Sub W := ⟨sRaw, hsCompat⟩
    refine ⟨sGlued, ?_, ?_⟩
    · intro Z₀ k hk
      apply Subtype.ext
      funext i Z g fi
      change sRaw i Z (g ≫ k) fi = (x k hk).1 i Z g fi
      have hmem : S (𝟙 Z ≫ (g ≫ k)) := by
        rw [Category.id_comp]
        exact S.downward_closed hk g
      have h1 := hsRaw i Z (g ≫ k) fi Z (𝟙 Z) hmem
      have hid_hom : homOver (𝟙 Z) fi = (isoMk (Over.mk (𝟙 Z ≫ fi)) fi (Category.id_comp fi).symm).hom := by
        ext; simp [isoMk, homOver]
      have htr : ∀ {a₁ a₂ : Z ⟶ U i} (ha : a₂ = a₁) (m : (M i).val.obj (op (Over.mk a₂))),
          HEq (((M i).val.map (isoMk (Over.mk a₁) a₂ ha).hom.op).hom m) m := by
        rintro _ a rfl m
        have hid : (isoMk (Over.mk a) a rfl).hom = 𝟙 (Over.mk a) := by ext; rfl
        rw [hid]
        exact heq_of_eq (hM_id i (Over.mk a) m)
      have h2 : HEq (((M i).val.map (homOver (𝟙 Z) fi).op).hom (sRaw i Z (g ≫ k) fi))
          (sRaw i Z (g ≫ k) fi) := by
        rw [hid_hom]
        exact htr (Category.id_comp fi).symm (sRaw i Z (g ≫ k) fi)
      have hcomp := hx g (𝟙 Z) hk hmem (by simp only [Category.id_comp])
      have hcomp' := congrArg (fun s : Sub Z => s.1 i Z (𝟙 Z) fi) hcomp
      change (x k hk).1 i Z (𝟙 Z ≫ g) fi = (x (𝟙 Z ≫ g ≫ k) hmem).1 i Z (𝟙 Z ≫ 𝟙 Z) fi at hcomp'
      have hcomp'' : (x k hk).1 i Z g fi = (x (𝟙 Z ≫ g ≫ k) hmem).1 i Z (𝟙 Z) fi := by
        simpa only [Category.id_comp] using hcomp'
      have h3 : HEq ((x (𝟙 Z ≫ g ≫ k) hmem).1 i Z (𝟙 Z) (𝟙 Z ≫ fi)) ((x k hk).1 i Z g fi) := by
        rw [hcomp'']
        have haux : ∀ {a₁ a₂ : Z ⟶ U i}, a₁ = a₂ →
            HEq ((x (𝟙 Z ≫ g ≫ k) hmem).1 i Z (𝟙 Z) a₁)
              ((x (𝟙 Z ≫ g ≫ k) hmem).1 i Z (𝟙 Z) a₂) := by
          rintro _ _ rfl; rfl
        exact haux (Category.id_comp fi)
      exact eq_of_heq ((h2.symm.trans (heq_of_eq h1)).trans h3)
    · intro s' hs'
      apply Subtype.ext
      funext i Z g fi
      refine hsRaw_uniq i Z g fi (s'.1 i Z g fi) ?_
      intro Z' h hh
      rw [s'.2.1 i Z' Z h g fi]
      have h1 := congrArg (fun t : Sub Z' => t.1 i Z' (𝟙 Z') (h ≫ fi)) (hs' (h ≫ g) hh)
      change s'.1 i Z' (𝟙 Z' ≫ h ≫ g) (h ≫ fi) = _ at h1
      rwa [Category.id_comp] at h1
  let L : SheafOfModules.{w} R := ⟨Lpre, hLsheaf⟩
  -- Construct the explicit isomorphism `Φ i : L.over (U i) ≅ M i` for each `i`.
  let isoMk' {i : ι} (V : Over (U i)) (f : V.left ⟶ U i) (hf : f = V.hom) :
      V ≅ Over.mk f :=
    Over.isoMk (Iso.refl V.left) (by show 𝟙 V.left ≫ f = V.hom; rw [Category.id_comp, hf])
  let Φ (i : ι) : L.over (U i) ≅ M i :=
    { hom :=
        { val :=
            { app := fun V =>
                ModuleCat.ofHom
                  (R := (R.over (U i)).obj.obj V)
                  (X := (L.over (U i)).val.obj V)
                  (Y := (M i).val.obj V)
                  { toFun := fun s => s.1 i V.unop.left (𝟙 V.unop.left) V.unop.hom
                    map_add' := fun _ _ => rfl
                    map_smul' := fun r s => by
                      change smulOver (R.obj.map (𝟙 V.unop.left).op r)
                          (s.1 i V.unop.left (𝟙 V.unop.left) V.unop.hom) =
                        r • s.1 i V.unop.left (𝟙 V.unop.left) V.unop.hom
                      dsimp only [smulOver]
                      rw [op_id, R.obj.map_id]
                      rfl }
              naturality := fun {V₁ V₂} k => by
                apply ModuleCat.hom_ext
                apply LinearMap.ext
                intro s
                let s' : Sub V₁.unop.left := s
                change s'.1 i V₂.unop.left (𝟙 V₂.unop.left ≫ k.unop.left) V₂.unop.hom =
                  ((M i).val.map k).hom (s'.1 i V₁.unop.left (𝟙 V₁.unop.left) V₁.unop.hom)
                rw [Category.id_comp]
                have hk_eq : k.unop =
                    (isoMk' V₂.unop (k.unop.left ≫ V₁.unop.hom) k.unop.w).hom ≫
                    homOver k.unop.left V₁.unop.hom := by
                  ext; simp [isoMk', homOver]
                change s'.1 i V₂.unop.left k.unop.left V₂.unop.hom =
                  ((M i).val.map k.unop.op).hom (s'.1 i V₁.unop.left (𝟙 V₁.unop.left) V₁.unop.hom)
                conv_rhs => rw [hk_eq]
                rw [← hM_comp i]
                have hstep := s'.2.1 i V₂.unop.left V₁.unop.left k.unop.left (𝟙 V₁.unop.left) V₁.unop.hom
                rw [Category.comp_id] at hstep
                change s'.1 i V₂.unop.left k.unop.left V₂.unop.hom =
                  ((M i).val.map (isoMk' V₂.unop (k.unop.left ≫ V₁.unop.hom) k.unop.w).hom.op).hom
                    (((M i).val.map (homOver k.unop.left V₁.unop.hom).op).hom
                      (s'.1 i V₁.unop.left (𝟙 V₁.unop.left) V₁.unop.hom))
                rw [hstep]
                have htr : ∀ {a₁ a₂ : V₂.unop.left ⟶ U i} (ha : a₂ = a₁),
                    ((M i).val.map (isoMk' (Over.mk a₁) a₂ ha).hom.op).hom
                      (s'.1 i V₂.unop.left k.unop.left a₂) = s'.1 i V₂.unop.left k.unop.left a₁ := by
                  rintro _ a rfl
                  have hid : (isoMk' (Over.mk a) a rfl).hom = 𝟙 (Over.mk a) := by ext; rfl
                  rw [hid]
                  exact hM_id i (Over.mk a) _
                exact (htr k.unop.w).symm } }
      inv :=
        { val :=
            { app := fun V =>
                ModuleCat.ofHom
                  (R := (R.over (U i)).obj.obj V)
                  (X := (M i).val.obj V)
                  (Y := (L.over (U i)).val.obj V)
                  { toFun := fun m =>
                      ⟨fun j Z g fj =>
                        (t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom m),
                       ⟨fun j Z' Z h g fj => by
                         dsimp only []
                         rw [← t_nat i j h (g ≫ V.unop.hom) fj, hM_comp i]
                         have hcongr : ∀ {a₁ a₂ : Z' ⟶ U i} (ha : a₁ = a₂)
                             (f₁ : Over.mk a₁ ⟶ V.unop) (f₂ : Over.mk a₂ ⟶ V.unop)
                             (hf : f₁.left = f₂.left),
                             (t i j a₁ (h ≫ fj)).hom.hom (((M i).val.map f₁.op).hom m) =
                             (t i j a₂ (h ≫ fj)).hom.hom (((M i).val.map f₂.op).hom m) := by
                           rintro _ _ rfl f₁ f₂ hf
                           have hfeq : f₁ = f₂ := Over.OverMorphism.ext hf
                           subst hfeq
                           rfl
                         exact hcongr (Category.assoc h g V.unop.hom).symm
                           (homOver h (g ≫ V.unop.hom) ≫ Over.homMk g rfl)
                           (Over.homMk (h ≫ g) rfl) rfl,
                        fun j k Z g fj fk => by
                          have hc := ConcreteCategory.congr_hom
                            (t_comp i j k (g ≫ V.unop.hom) fj fk)
                            (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom m)
                          exact hc⟩⟩
                    map_add' := fun m₁ m₂ => by
                      apply Subtype.ext
                      funext j Z g fj
                      change (t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom (m₁ + m₂)) =
                        (t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom m₁) +
                        (t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom m₂)
                      rw [((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom.map_add]
                      exact (t i j (g ≫ V.unop.hom) fj).hom.hom.map_add _ _
                    map_smul' := fun r m => by
                      apply Subtype.ext
                      funext j Z g fj
                      change (t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom (r • m)) =
                        smulOver (R.obj.map g.op r) ((t i j (g ≫ V.unop.hom) fj).hom.hom
                          (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom m))
                      have hs := ((M i).val.map
                        (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom.map_smul r m
                      rw [hs]
                      let a : (R.over (U i)).obj.obj (op (Over.mk (g ≫ V.unop.hom))) :=
                        R.obj.map g.op r
                      exact (t i j (g ≫ V.unop.hom) fj).hom.hom.map_smul a _ }
              naturality := fun {V₁ V₂} k => by
                apply ModuleCat.hom_ext
                apply LinearMap.ext
                intro m
                apply Subtype.ext
                funext j Z g fj
                change (t i j (g ≫ V₂.unop.hom) fj).hom.hom
                    (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V₂.unop.hom) ⟶ V₂.unop).op).hom
                      (((M i).val.map k.unop.op).hom m)) =
                  (t i j ((g ≫ k.unop.left) ≫ V₁.unop.hom) fj).hom.hom
                    (((M i).val.map (Over.homMk (g ≫ k.unop.left) rfl :
                      Over.mk ((g ≫ k.unop.left) ≫ V₁.unop.hom) ⟶ V₁.unop).op).hom m)
                rw [hM_comp i]
                have hcongr : ∀ {a₁ a₂ : Z ⟶ U i} (ha : a₁ = a₂)
                    (f₁ : Over.mk a₁ ⟶ V₁.unop) (f₂ : Over.mk a₂ ⟶ V₁.unop)
                    (hf : f₁.left = f₂.left),
                    (t i j a₁ fj).hom.hom (((M i).val.map f₁.op).hom m) =
                    (t i j a₂ fj).hom.hom (((M i).val.map f₂.op).hom m) := by
                  rintro _ _ rfl f₁ f₂ hf
                  have hfeq : f₁ = f₂ := Over.OverMorphism.ext hf
                  subst hfeq
                  rfl
                exact hcongr (by rw [Category.assoc, k.unop.w])
                  ((Over.homMk g rfl : Over.mk (g ≫ V₂.unop.hom) ⟶ V₂.unop) ≫ k.unop)
                  (Over.homMk (g ≫ k.unop.left) rfl) rfl } }
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply Subtype.ext
        funext j Z g fj
        change (t i j (g ≫ V.unop.hom) fj).hom.hom
            (((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom
              (s.1 i V.unop.left (𝟙 V.unop.left) V.unop.hom)) = s.1 j Z g fj
        have h1 := s.2.1 i Z V.unop.left g (𝟙 V.unop.left) V.unop.hom
        rw [Category.comp_id] at h1
        change ((M i).val.map (Over.homMk g rfl : Over.mk (g ≫ V.unop.hom) ⟶ V.unop).op).hom
            (s.1 i V.unop.left (𝟙 V.unop.left) V.unop.hom) = s.1 i Z g (g ≫ V.unop.hom) at h1
        rw [h1]
        exact s.2.2 i j Z g (g ≫ V.unop.hom) fj
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        change (t i i (𝟙 V.unop.left ≫ V.unop.hom) V.unop.hom).hom.hom
            (((M i).val.map (Over.homMk (𝟙 V.unop.left) rfl :
              Over.mk (𝟙 V.unop.left ≫ V.unop.hom) ⟶ V.unop).op).hom m) = m
        have hcongr : ∀ {a₁ a₂ : V.unop.left ⟶ U i} (ha : a₁ = a₂)
            (f : Over.mk a₁ ⟶ Over.mk a₂) (hf : f.left = 𝟙 V.unop.left)
            (m' : (M i).val.obj (op (Over.mk a₂))),
            (t i i a₁ a₂).hom.hom (((M i).val.map f.op).hom m') = m' := by
          rintro a _ rfl f hf m'
          have hfeq : f = 𝟙 (Over.mk a) := Over.OverMorphism.ext hf
          rw [hfeq, t_id i a]
          exact hM_id i (Over.mk a) m'
        exact hcongr (Category.id_comp V.unop.hom)
          (Over.homMk (𝟙 V.unop.left) rfl : Over.mk (𝟙 V.unop.left ≫ V.unop.hom) ⟶ Over.mk V.unop.hom)
          rfl m }
  exact ⟨L, Φ, fun i j W fi fj x =>
    let x' : Sub W := x
    x'.2.2 i j W (𝟙 W) fi fj⟩

/-- Invertibility of a sheaf of modules on a small site is local on a covering family of the
terminal object. -/
theorem isInvertible_of_coversTop_over
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) AddCommGrpCat.{w}]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J RingCat.{w}) (L : SheafOfModules.{w} R)
    {ι : Type w} (U : ι → C) (hU : J.CoversTop U)
    (hInv : ∀ i : ι, TauCeti.SheafOfModules.IsInvertible (R := R.over (U i)) (L.over (U i))) :
    TauCeti.SheafOfModules.IsInvertible (R := R) L := by
  classical
  let t (i : ι) : LocalTrivializations (L.over (U i)) :=
    letI := hInv i
    LocalTrivializations.ofIsInvertible (L.over (U i))
  let I : Type w := Σ i : ι, (t i).I
  let Y : I → C := fun p => ((t p.1).X p.2).left
  have hcov : J.CoversTop Y := by
    intro W
    refine J.transitive (hU W) _ ?_
    intro Z g hg
    rw [Sieve.mem_ofObjects_iff] at hg
    obtain ⟨i, ⟨fi⟩⟩ := hg
    have hti : Sieve.ofObjects (t i).X (Over.mk fi) ∈ (J.over (U i)) (Over.mk fi) :=
      (t i).coversTop (Over.mk fi)
    change Sieve.overEquiv (Over.mk fi) (Sieve.ofObjects (t i).X (Over.mk fi)) ∈ J Z at hti
    refine J.superset_covering ?_ hti
    intro Z' h hh
    change (Sieve.ofObjects Y W).arrows (h ≫ g)
    obtain ⟨a, g', h₁, hg', rfl⟩ := hh
    rw [Sieve.mem_ofObjects_iff] at hg'
    obtain ⟨k, ⟨b⟩⟩ := hg'
    rw [Sieve.mem_ofObjects_iff]
    exact ⟨⟨i, k⟩, ⟨h₁ ≫ b.left⟩⟩
  let iso (p : I) : SheafOfModules.free (R := R.over (Y p)) PUnit ≅ L.over (Y p) :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over (Y p))) ≪≫
      SheafOfModules.overOverEquivalenceInverseUnitIso (R := R) (U p.1) ((t p.1).X p.2) ≪≫
      (SheafOfModules.overOverEquivalence (R := R) (U p.1) ((t p.1).X p.2)).inverse.mapIso
        ((TauCeti.SheafOfModules.freePUnitIsoUnit ((R.over (U p.1)).over ((t p.1).X p.2))).symm ≪≫
          (t p.1).iso p.2) ≪≫
      SheafOfModules.overOverEquivalenceInverseObjIso (R := R) L (U p.1) ((t p.1).X p.2)
  exact LocalTrivializations.isInvertible
    { I := I
      X := Y
      coversTop := hcov
      iso := iso }

/-- Transport invertibility of a sheaf of modules backward along a pushforward equivalence of
ringed sites. -/
theorem isInvertible_of_pushforward_equiv
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf K RingCat.{w}) (S : Sheaf J RingCat.{w})
    (e : C ≌ D) [e.functor.IsContinuous J K] [e.functor.IsCocontinuous J K]
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    [IsIso φ]
    (M : SheafOfModules.{w} R)
    (hM : TauCeti.SheafOfModules.IsInvertible (R := R) M) :
    TauCeti.SheafOfModules.IsInvertible (R := S) ((SheafOfModules.pushforward.{w} φ).obj M) := by
  classical
  let t : LocalTrivializations M :=
    letI := hM
    LocalTrivializations.ofIsInvertible M
  let Y : t.I → C := fun i => e.inverse.obj (t.X i)
  have hcov : J.CoversTop Y := by
    intro W
    have hK : Sieve.ofObjects t.X (e.functor.obj W) ∈ K (e.functor.obj W) :=
      t.coversTop (e.functor.obj W)
    have hJ : (Sieve.ofObjects t.X (e.functor.obj W)).functorPullback e.functor ∈ J W :=
      e.functor.cover_lift J K hK
    refine J.superset_covering ?_ hJ
    intro Z g hg
    change (Sieve.ofObjects t.X (e.functor.obj W)).arrows (e.functor.map g) at hg
    rw [Sieve.mem_ofObjects_iff] at hg ⊢
    obtain ⟨i, ⟨a⟩⟩ := hg
    exact ⟨i, ⟨e.unit.app Z ≫ e.inverse.map a⟩⟩
  have hφ_iso : ∀ Z : Cᵒᵖ, IsIso (φ.hom.app Z) := fun Z => by
    have _inst : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf J RingCat.{w}).map φ))
    exact inferInstance
  let iso (i : t.I) :
      SheafOfModules.free (R := S.over (Y i)) PUnit ≅
        ((SheafOfModules.pushforward.{w} φ).obj M).over (Y i) := by
    let ψ : SheafOfModules.unit (R.over (t.X i)) ≅ M.over (t.X i) :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over (t.X i))).symm ≪≫ t.iso i
    let mapObj (V : Over (Y i)) : Over (t.X i) :=
      Over.mk (e.functor.map V.hom ≫ e.counit.app (t.X i))
    let mapHom {V₁ V₂ : Over (Y i)} (f : V₁ ⟶ V₂) : mapObj V₁ ⟶ mapObj V₂ :=
      Over.homMk (e.functor.map f.left) (by
        change e.functor.map f.left ≫ e.functor.map V₂.hom ≫ e.counit.app (t.X i) =
          e.functor.map V₁.hom ≫ e.counit.app (t.X i)
        rw [← Category.assoc, ← e.functor.map_comp, Over.w])
    let φIso (Z : Cᵒᵖ) : S.obj.obj Z ≅ R.obj.obj (op (e.functor.obj Z.unop)) :=
      @asIso _ _ _ _ (φ.hom.app Z) (hφ_iso Z)
    let unitIso : SheafOfModules.unit (S.over (Y i)) ≅
        ((SheafOfModules.pushforward.{w} φ).obj M).over (Y i) :=
      { hom :=
          { val :=
              { app := fun V =>
                  ModuleCat.ofHom
                    (R := (S.over (Y i)).obj.obj V)
                    (X := (SheafOfModules.unit (S.over (Y i))).val.obj V)
                    (Y := (((SheafOfModules.pushforward.{w} φ).obj M).over (Y i)).val.obj V)
                    { toFun := fun s =>
                        (ψ.hom.val.app (op (mapObj V.unop))).hom
                          ((φIso (op V.unop.left)).hom.hom (s : S.obj.obj (op V.unop.left)))
                      map_add' := fun s₁ s₂ => by
                        let a₁ : S.obj.obj (op V.unop.left) := s₁
                        let a₂ : S.obj.obj (op V.unop.left) := s₂
                        change (ψ.hom.val.app (op (mapObj V.unop))).hom
                            ((φIso (op V.unop.left)).hom.hom (a₁ + a₂)) =
                          (ψ.hom.val.app (op (mapObj V.unop))).hom
                              ((φIso (op V.unop.left)).hom.hom a₁) +
                            (ψ.hom.val.app (op (mapObj V.unop))).hom
                              ((φIso (op V.unop.left)).hom.hom a₂)
                        rw [map_add]
                        exact (ψ.hom.val.app (op (mapObj V.unop))).hom.map_add
                          ((φIso (op V.unop.left)).hom.hom a₁)
                          ((φIso (op V.unop.left)).hom.hom a₂)
                      map_smul' := fun r s => by
                        let r' : S.obj.obj (op V.unop.left) := r
                        let s' : S.obj.obj (op V.unop.left) := s
                        let c : (R.over (t.X i)).obj.obj (op (mapObj V.unop)) :=
                          (φIso (op V.unop.left)).hom.hom r'
                        change (ψ.hom.val.app (op (mapObj V.unop))).hom
                            ((φIso (op V.unop.left)).hom.hom (r' * s')) =
                          c • (ψ.hom.val.app (op (mapObj V.unop))).hom
                              ((φIso (op V.unop.left)).hom.hom s')
                        rw [map_mul]
                        exact (ψ.hom.val.app (op (mapObj V.unop))).hom.map_smul c
                          ((φIso (op V.unop.left)).hom.hom s') }
                naturality := fun {V₁ V₂} f => by
                  apply ModuleCat.hom_ext
                  apply LinearMap.ext
                  intro s
                  let s' : S.obj.obj (op V₁.unop.left) := s
                  have hnatφ := ConcreteCategory.congr_hom
                    (φ.hom.naturality f.unop.left.op) s'
                  have hnatψ := ConcreteCategory.congr_hom
                    (ψ.hom.val.naturality (mapHom f.unop).op)
                    ((φIso (op V₁.unop.left)).hom.hom s')
                  change (ψ.hom.val.app (op (mapObj V₂.unop))).hom
                      ((φIso (op V₂.unop.left)).hom.hom (S.obj.map f.unop.left.op s')) =
                    (M.val.map (e.functor.map f.unop.left).op).hom
                      ((ψ.hom.val.app (op (mapObj V₁.unop))).hom
                        ((φIso (op V₁.unop.left)).hom.hom s'))
                  change (φ.hom.app (op V₂.unop.left)).hom (S.obj.map f.unop.left.op s') =
                    R.obj.map (e.functor.map f.unop.left).op ((φ.hom.app (op V₁.unop.left)).hom s')
                    at hnatφ
                  change (ψ.hom.val.app (op (mapObj V₂.unop))).hom
                      (R.obj.map (e.functor.map f.unop.left).op
                        ((φIso (op V₁.unop.left)).hom.hom s')) =
                    (M.val.map (e.functor.map f.unop.left).op).hom
                      ((ψ.hom.val.app (op (mapObj V₁.unop))).hom
                        ((φIso (op V₁.unop.left)).hom.hom s')) at hnatψ
                  exact (congrArg (ψ.hom.val.app (op (mapObj V₂.unop))).hom hnatφ).trans hnatψ } }
        inv :=
          { val :=
              { app := fun V =>
                  ModuleCat.ofHom
                    (R := (S.over (Y i)).obj.obj V)
                    (X := (((SheafOfModules.pushforward.{w} φ).obj M).over (Y i)).val.obj V)
                    (Y := (SheafOfModules.unit (S.over (Y i))).val.obj V)
                    { toFun := fun m =>
                        (φIso (op V.unop.left)).inv.hom
                          ((ψ.inv.val.app (op (mapObj V.unop))).hom
                            (m : (M.over (t.X i)).val.obj (op (mapObj V.unop))))
                      map_add' := fun m₁ m₂ => by
                        let n₁ : (M.over (t.X i)).val.obj (op (mapObj V.unop)) := m₁
                        let n₂ : (M.over (t.X i)).val.obj (op (mapObj V.unop)) := m₂
                        change (φIso (op V.unop.left)).inv.hom
                            ((ψ.inv.val.app (op (mapObj V.unop))).hom (n₁ + n₂)) =
                          (φIso (op V.unop.left)).inv.hom
                              ((ψ.inv.val.app (op (mapObj V.unop))).hom n₁) +
                            (φIso (op V.unop.left)).inv.hom
                              ((ψ.inv.val.app (op (mapObj V.unop))).hom n₂)
                        rw [(ψ.inv.val.app (op (mapObj V.unop))).hom.map_add n₁ n₂]
                        exact map_add (φIso (op V.unop.left)).inv.hom _ _
                      map_smul' := fun r m => by
                        let r' : S.obj.obj (op V.unop.left) := r
                        let m' : (M.over (t.X i)).val.obj (op (mapObj V.unop)) := m
                        let c : (R.over (t.X i)).obj.obj (op (mapObj V.unop)) :=
                          (φIso (op V.unop.left)).hom.hom r'
                        change (φIso (op V.unop.left)).inv.hom
                            ((ψ.inv.val.app (op (mapObj V.unop))).hom (c • m')) =
                          r' * (φIso (op V.unop.left)).inv.hom
                            ((ψ.inv.val.app (op (mapObj V.unop))).hom m')
                        have hψ := (ψ.inv.val.app (op (mapObj V.unop))).hom.map_smul c m'
                        rw [hψ]
                        let u : R.obj.obj (op (e.functor.obj V.unop.left)) :=
                          (ψ.inv.val.app (op (mapObj V.unop))).hom m'
                        change (φIso (op V.unop.left)).inv.hom
                            ((φIso (op V.unop.left)).hom.hom r' * u) = _
                        rw [map_mul]
                        have hinv := ConcreteCategory.congr_hom (φIso (op V.unop.left)).hom_inv_id r'
                        change (φIso (op V.unop.left)).inv.hom
                            ((φIso (op V.unop.left)).hom.hom r') = r' at hinv
                        rw [hinv] }
                naturality := fun {V₁ V₂} f => by
                  apply ModuleCat.hom_ext
                  apply LinearMap.ext
                  intro m
                  let m' : (M.over (t.X i)).val.obj (op (mapObj V₁.unop)) := m
                  have hnatψ := ConcreteCategory.congr_hom
                    (ψ.inv.val.naturality (mapHom f.unop).op) m'
                  change (ψ.inv.val.app (op (mapObj V₂.unop))).hom
                      ((M.val.map (e.functor.map f.unop.left).op).hom m') =
                    R.obj.map (e.functor.map f.unop.left).op
                      ((ψ.inv.val.app (op (mapObj V₁.unop))).hom m') at hnatψ
                  change (φIso (op V₂.unop.left)).inv.hom
                      ((ψ.inv.val.app (op (mapObj V₂.unop))).hom
                        ((M.val.map (e.functor.map f.unop.left).op).hom m')) =
                    S.obj.map f.unop.left.op
                      ((φIso (op V₁.unop.left)).inv.hom
                        ((ψ.inv.val.app (op (mapObj V₁.unop))).hom m'))
                  rw [hnatψ]
                  let r : R.obj.obj (op (e.functor.obj V₁.unop.left)) :=
                    (ψ.inv.val.app (op (mapObj V₁.unop))).hom m'
                  have hnatφ := ConcreteCategory.congr_hom
                    (φ.hom.naturality f.unop.left.op) ((φIso (op V₁.unop.left)).inv.hom r)
                  change (φIso (op V₂.unop.left)).hom.hom
                      (S.obj.map f.unop.left.op ((φIso (op V₁.unop.left)).inv.hom r)) =
                    R.obj.map (e.functor.map f.unop.left).op
                      ((φIso (op V₁.unop.left)).hom.hom ((φIso (op V₁.unop.left)).inv.hom r)) at hnatφ
                  have hinv1 := ConcreteCategory.congr_hom (φIso (op V₁.unop.left)).inv_hom_id r
                  change (φIso (op V₁.unop.left)).hom.hom ((φIso (op V₁.unop.left)).inv.hom r) = r at hinv1
                  rw [hinv1] at hnatφ
                  rw [← hnatφ]
                  exact ConcreteCategory.congr_hom (φIso (op V₂.unop.left)).hom_inv_id _ } }
        hom_inv_id := by
          apply SheafOfModules.hom_ext
          apply PresheafOfModules.hom_ext
          intro V
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro s
          let s' : S.obj.obj (op V.unop.left) := s
          change (φIso (op V.unop.left)).inv.hom
              ((ψ.inv.val.app (op (mapObj V.unop))).hom
                ((ψ.hom.val.app (op (mapObj V.unop))).hom
                  ((φIso (op V.unop.left)).hom.hom s'))) = s'
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun k => k.val.app (op (mapObj V.unop))) ψ.hom_inv_id)
            ((φIso (op V.unop.left)).hom.hom s')
          change (ψ.inv.val.app (op (mapObj V.unop))).hom
              ((ψ.hom.val.app (op (mapObj V.unop))).hom ((φIso (op V.unop.left)).hom.hom s')) =
            (φIso (op V.unop.left)).hom.hom s' at h1
          rw [h1]
          exact ConcreteCategory.congr_hom (φIso (op V.unop.left)).hom_inv_id s'
        inv_hom_id := by
          apply SheafOfModules.hom_ext
          apply PresheafOfModules.hom_ext
          intro V
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro m
          let m' : (M.over (t.X i)).val.obj (op (mapObj V.unop)) := m
          change (ψ.hom.val.app (op (mapObj V.unop))).hom
              ((φIso (op V.unop.left)).hom.hom
                ((φIso (op V.unop.left)).inv.hom
                  ((ψ.inv.val.app (op (mapObj V.unop))).hom m'))) = m'
          have h1 := ConcreteCategory.congr_hom (φIso (op V.unop.left)).inv_hom_id
            ((ψ.inv.val.app (op (mapObj V.unop))).hom m')
          change (φIso (op V.unop.left)).hom.hom
              ((φIso (op V.unop.left)).inv.hom ((ψ.inv.val.app (op (mapObj V.unop))).hom m')) =
            (ψ.inv.val.app (op (mapObj V.unop))).hom m' at h1
          rw [h1]
          have h2 := ConcreteCategory.congr_hom
            (congrArg (fun k => k.val.app (op (mapObj V.unop))) ψ.inv_hom_id) m'
          exact h2 }
    exact TauCeti.SheafOfModules.freePUnitIsoUnit (S.over (Y i)) ≪≫ unitIso
  exact LocalTrivializations.isInvertible
    { I := t.I
      X := Y
      coversTop := hcov
      iso := iso }

end HodgeAtoms
