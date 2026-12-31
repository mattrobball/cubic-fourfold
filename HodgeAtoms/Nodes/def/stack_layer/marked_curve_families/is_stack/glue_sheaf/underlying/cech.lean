module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying.transport
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import TauCeti.CategoryTheory.Sites.Over.Yoneda

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

variable {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ T}
  {X : ι → SchemePresheaf.{u}} {π : ∀ i, X i ⟶ yoneda.obj (U i)}
  {φ : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k),
      g ≫ f i = h ≫ f k →
      (pullback (π i) (yoneda.map g) ⟶ pullback (π k) (yoneda.map h))}
  {hφ_snd : ∀ (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k), φ V i k g h w ≫ pullback.snd _ _ = pullback.snd _ _}
  {hφ_nat : ∀ (V V' : Scheme.{u}) (r : V' ⟶ V) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
      (w : g ≫ f i = h ≫ f k),
      φ V' i k (r ≫ g) (r ≫ h)
          ((Category.assoc r g (f i)).trans
            ((congrArg (r ≫ ·) w).trans (Category.assoc r h (f k)).symm)) ≫
          pullback.map (π k) (yoneda.map (r ≫ h)) (π k) (yoneda.map h) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Functor.map_comp yoneda r h)) =
        pullback.map (π i) (yoneda.map (r ≫ g)) (π i) (yoneda.map g) (𝟙 _) (yoneda.map r)
            (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Functor.map_comp yoneda r g)) ≫ φ V i k g h w}
  {hφ_id : ∀ (V : Scheme.{u}) (i : ι) (g : V ⟶ U i), φ V i i g g rfl = 𝟙 _}
  {hφ_comp : ∀ (V : Scheme.{u}) (i k l : ι) (g : V ⟶ U i) (h : V ⟶ U k) (e : V ⟶ U l)
      (w₁ : g ≫ f i = h ≫ f k) (w₂ : h ≫ f k = e ≫ f l),
      φ V i k g h w₁ ≫ φ V k l h e w₂ = φ V i l g e (w₁.trans w₂)}
  {K : Type u} {ε : K → ι}

/-- **A Čech section over `(V, q)`**, for schemes `U i` with `f i : U i ⟶ T`, presheaves
`X i` with `π i : X i ⟶ yoneda.obj (U i)`, transition morphisms `φ`, and the selected small
subfamily `ε : K → ι`: a family of elements `s k` of `X (ε k)` over the pullback
`pullback q (f (ε k))`, lying over the second projection, whose transports along `φ` to
triple overlaps `pullback (pullback.snd q (f (ε k)) ≫ f (ε k)) (f (ε l))` agree with the
restrictions of the `s l` along the pullback lift. No coherence on `φ`, covering or sheaf
hypothesis is needed to form this type. This is the section type of the glued presheaf on
`Over T` in the proof of `fppfPresheafDescentGlue`, following TauCeti
`pseudofunctorOver.GlueSection` (Stacks Tag 04TR) restricted to the small subfamily,
transported on elements as in `descentTransportElem`. -/
def cechSection {V : Scheme.{u}} (q : V ⟶ T) : Type u :=
  { s : ∀ k : K, { x : (X (ε k)).obj (op (pullback q (f (ε k)))) //
        (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k)))) } //
    ∀ k l : K,
      descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
          (w := show (pullback.fst _ _ ≫ pullback.snd q (f (ε k))) ≫ f (ε k) =
              pullback.snd _ _ ≫ f (ε l) from by
            rw [Category.assoc]; exact pullback.condition)
          ((X (ε k)).map (pullback.fst _ _).op (s k).1)
          (descentOver_map (pullback.fst _ _) _ (s k).2) =
        (X (ε l)).map
          (pullback.lift (pullback.fst _ _ ≫ pullback.fst q (f (ε k)))
            (pullback.snd _ _) (by
              simp only [Category.assoc, pullback.condition])).op (s l).1 }

include hφ_nat in
/-- **The Čech presheaf on `Over T`** of `fppfPresheafDescentGlue`, for the covering family
`f i : U i ⟶ T`, presheaves `X i` with `π i`, transition morphisms `φ` (natural under change
of test scheme, `hφ_nat`) and the selected small subfamily `ε : K → ι`: at `(V, q)` its
sections are Čech sections over `(V, q)`, and restriction along a morphism over `T` is given
componentwise along the induced `pullback.map`. -/
noncomputable def cechPresheaf : (Over T)ᵒᵖ ⥤ Type u where
  obj V := cechSection (f := f) (X := X) (π := π) (φ := φ) (K := K) (ε := ε) V.unop.hom
  map {A B} r := ↾fun s =>
    ⟨fun k => ⟨(X (ε k)).map
        (pullback.map B.unop.hom (f (ε k)) A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k)))
          (𝟙 T) (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp)).op (s.1 k).1, by
        rw [descentOver_map _ _ (s.1 k).2]
        simp⟩, by
      intro k l
      have hQ : pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
            A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
            (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
          (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) ≫
          pullback.lift (pullback.fst (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst A.unop.hom (f (ε k)))
            (pullback.snd (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp only [Category.assoc, pullback.condition]) =
          pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst B.unop.hom (f (ε k)))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp only [Category.assoc, pullback.condition]) ≫
          pullback.map B.unop.hom (f (ε l)) A.unop.hom (f (ε l)) r.unop.left (𝟙 (U (ε l)))
            (𝟙 T) (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp) := by
        apply pullback.hom_ext <;>
          simp [pullback.lift_fst, pullback.lift_snd, pullback.condition]
      have hin : (X (ε k)).map (pullback.fst _ _).op ((X (ε k)).map
            (pullback.map B.unop.hom (f (ε k)) A.unop.hom (f (ε k)) r.unop.left
              (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp)).op
            (s.1 k).1) =
          (X (ε k)).map ((pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
              A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) :
            pullback (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
              pullback (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op)
            ((X (ε k)).map (pullback.fst _ _).op (s.1 k).1) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          pullback.lift_fst]
      trans descentTransportElem (φ := φ)
        (w := (Category.assoc (pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
              A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) :
            pullback (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
              pullback (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)))
          (pullback.fst (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd A.unop.hom (f (ε k))) (f (ε k))).trans
          ((congrArg ((pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
              A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) :
            pullback (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
              pullback (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ ·) (show (pullback.fst (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd A.unop.hom (f (ε k))) ≫ f (ε k) = (pullback.snd (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
          rw [Category.assoc]; exact pullback.condition)).trans
            (Category.assoc (pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
              A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) :
            pullback (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
              pullback (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)))
          (pullback.snd (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (f (ε l))).symm))
        ((X (ε k)).map ((pullback.lift (pullback.fst (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.map B.unop.hom (f (ε k))
              A.unop.hom (f (ε k)) r.unop.left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp))
            (pullback.snd (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) :
            pullback (pullback.snd B.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
              pullback (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op)
            ((X (ε k)).map (pullback.fst _ _).op (s.1 k).1))
        (descentOver_map _ _ (descentOver_map _ _ (s.1 k).2))
      · exact descentTransportElem_congr₂ (by simp [pullback.lift_fst, pullback.lift_snd])
          (by simp [pullback.lift_snd]) hin _ _ _ _
      · rw [descentTransportElem_nat (hφ_nat := hφ_nat) _ (show (pullback.fst (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd A.unop.hom (f (ε k))) ≫ f (ε k) = (pullback.snd (pullback.snd A.unop.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
          rw [Category.assoc]; exact pullback.condition) _
            (descentOver_map _ _ (s.1 k).2) (descentOver_map _ _ (descentOver_map _ _ (s.1 k).2)),
          s.2 k l,
          ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hQ]⟩
  map_id V := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext s
    apply Subtype.ext
    funext k
    apply Subtype.ext
    have hmap : pullback.map V.unop.hom (f (ε k)) V.unop.hom (f (ε k)) (𝟙 V.unop.left)
          (𝟙 (U (ε k))) (𝟙 T) (by simp) (by simp) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    calc (X (ε k)).map (pullback.map V.unop.hom (f (ε k)) V.unop.hom (f (ε k))
            (𝟙 V.unop.left) (𝟙 (U (ε k))) (𝟙 T) (by simp) (by simp)).op (s.1 k).1
        = (X (ε k)).map (𝟙 _).op (s.1 k).1 :=
          congrArg (fun a => (X (ε k)).map a.op (s.1 k).1) hmap
      _ = (s.1 k).1 := by simp
  map_comp {A B C} r r' := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext s
    apply Subtype.ext
    funext k
    apply Subtype.ext
    have hmap : pullback.map C.unop.hom (f (ε k)) B.unop.hom (f (ε k)) r'.unop.left
          (𝟙 (U (ε k))) (𝟙 T)
          (by rw [Category.comp_id]; exact (Over.w r'.unop).symm) (by simp) ≫
          pullback.map B.unop.hom (f (ε k)) A.unop.hom (f (ε k)) r.unop.left
          (𝟙 (U (ε k))) (𝟙 T)
          (by rw [Category.comp_id]; exact (Over.w r.unop).symm) (by simp) =
        pullback.map C.unop.hom (f (ε k)) A.unop.hom (f (ε k)) (r'.unop.left ≫ r.unop.left)
          (𝟙 (U (ε k))) (𝟙 T)
          (by rw [Category.comp_id]; exact (Over.w (r ≫ r').unop).symm)
          (by simp) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    change (X (ε k)).map (pullback.map C.unop.hom (f (ε k)) A.unop.hom (f (ε k))
        (r ≫ r').unop.left (𝟙 (U (ε k))) (𝟙 T) _ _).op (s.1 k).1 =
      (X (ε k)).map (pullback.map C.unop.hom (f (ε k)) B.unop.hom (f (ε k)) r'.unop.left
        (𝟙 (U (ε k))) (𝟙 T) _ _).op
        ((X (ε k)).map (pullback.map B.unop.hom (f (ε k)) A.unop.hom (f (ε k)) r.unop.left
          (𝟙 (U (ε k))) (𝟙 T) _ _).op (s.1 k).1)
    simp only [← Functor.map_comp_apply, ← op_comp]
    exact (congrArg (fun a => (X (ε k)).map a.op (s.1 k).1) hmap).symm
include hφ_snd hφ_nat hφ_comp in
/-- Assume every `X i` is an fppf sheaf. Then the Čech presheaf is a sheaf for the
induced fppf topology on `Over T`. Each component
is the sheaf `(Over.pullback (f (ε k))).op ⋙ F_k` with
`F_k := (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj (Over.mk (π (ε k)))`,
a sheaf by TauCeti
`GrothendieckTopology.isSheaf_overYonedaEquivPresheafOver_iff` and continuity of
`Over.pullback`; the agreement condition is between maps into sheaves, hence separated
presheaves, so the subtype of agreeing families is again a sheaf. -/
@[blueprint "fppf_presheaf_descent_glue_cech_isSheaf"]
theorem cechPresheaf_isSheaf
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i)) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over T)
      (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro Y R hR x hx
  have hQ : ∀ k, Presieve.IsSheaf (Scheme.fppfTopology.over T)
      ((Over.pullback (f (ε k))).op ⋙
        (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj (Over.mk (π (ε k)))) := by
    intro k
    have hyon : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (U (ε k))) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    have hFk : Presieve.IsSheaf (Scheme.fppfTopology.over (U (ε k)))
        ((TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj (Over.mk (π (ε k)))) :=
      (GrothendieckTopology.isSheaf_overYonedaEquivPresheafOver_iff _ hyon _).mpr (hX (ε k))
    exact Functor.op_comp_isSheaf_of_isSheaf_type _ _ hFk
  have hmapkind : ∀ (k : K) {Z₁ Z₂ : Over T} (g : Z₁ ⟶ Z₂),
      ((Over.pullback (f (ε k))).map g).left =
        pullback.map Z₁.hom (f (ε k)) Z₂.hom (f (ε k)) g.left (𝟙 (U (ε k))) (𝟙 T)
          (by rw [Category.comp_id]; exact (Over.w g).symm) (by simp) := by
    intro k Z₁ Z₂ g
    apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
  have hval : ∀ (k : K) {Z₁ Z₂ : Over T} (g : Z₁ ⟶ Z₂)
      (u : ((Over.pullback (f (ε k))).op ⋙
        (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj
          (Over.mk (π (ε k)))).obj (op Z₂)),
      (((Over.pullback (f (ε k))).op ⋙
        (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj
          (Over.mk (π (ε k)))).map g.op u).val =
        (X (ε k)).map (pullback.map Z₁.hom (f (ε k)) Z₂.hom (f (ε k)) g.left
          (𝟙 (U (ε k))) (𝟙 T)
          (by rw [Category.comp_id]; exact (Over.w g).symm) (by simp)).op u.val := by
    intro k Z₁ Z₂ g u
    exact congrArg (fun a => (X (ε k)).map a.op u.val) (hmapkind k g)
  set xk : ∀ k, Presieve.FamilyOfElements
      ((Over.pullback (f (ε k))).op ⋙
        (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj (Over.mk (π (ε k))))
      R.arrows := fun k Z g hg => ⟨((x g hg).1 k).1, ⟨((x g hg).1 k).2⟩⟩ with hxk_def
  have hxk' : ∀ k, (xk k).Compatible := by
    intro k Z₁ Z₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    apply OverPresheafAux.OverArrows.ext
    have hcomp := congrArg (fun s => ((s.1 k).1)) (hx g₁ g₂ h₁ h₂ e)
    rw [hval k g₁, hval k g₂]
    show (X (ε k)).map (pullback.map W.hom (f (ε k)) Z₁.hom (f (ε k)) g₁.left
        (𝟙 (U (ε k))) (𝟙 T) _ _).op ((x f₁ h₁).1 k).1 =
      (X (ε k)).map (pullback.map W.hom (f (ε k)) Z₂.hom (f (ε k)) g₂.left
        (𝟙 (U (ε k))) (𝟙 T) _ _).op ((x f₂ h₂).1 k).1
    exact hcomp
  set tk : ∀ k, ((Over.pullback (f (ε k))).op ⋙
      (TauCeti.overYonedaEquivPresheafOver (U (ε k))).functor.obj (Over.mk (π (ε k)))).obj
      (op Y) :=
    fun k => (hQ k R hR).amalgamate (xk k) (hxk' k) with htk_def
  have hagree : ∀ k l : K,
      descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
          (w := show (pullback.fst _ _ ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
              pullback.snd _ _ ≫ f (ε l) from by
            rw [Category.assoc]; exact pullback.condition)
          ((X (ε k)).map (pullback.fst _ _).op (tk k).val)
          (descentOver_map _ _ (tk k).app_val) =
        (X (ε l)).map
          (pullback.lift (pullback.fst _ _ ≫ pullback.fst Y.hom (f (ε k)))
            (pullback.snd _ _) (by
              simp only [Category.assoc, pullback.condition])).op (tk l).val := by
    intro k l
    have hFk_l : Presieve.IsSheaf (Scheme.fppfTopology.over (U (ε l)))
        ((TauCeti.overYonedaEquivPresheafOver (U (ε l))).functor.obj (Over.mk (π (ε l)))) :=
      (GrothendieckTopology.isSheaf_overYonedaEquivPresheafOver_iff _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _) _).mpr (hX (ε l))
    set Wl : Over (U (ε l)) := Over.mk
      (pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) with hWl
    set liftW : pullback (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ⟶
        pullback Y.hom (f (ε l)) :=
      pullback.lift (pullback.fst _ _ ≫ pullback.fst Y.hom (f (ε k))) (pullback.snd _ _)
        (by simp only [Category.assoc, pullback.condition]) with hliftW
    set m : Wl ⟶ (Over.pullback (f (ε l))).obj Y := Over.homMk liftW (by
        show liftW ≫ pullback.snd Y.hom (f (ε l)) =
          pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))
        simp [hliftW]) with hm
    set m' : (Over.map (f (ε l))).obj Wl ⟶ Y :=
      Over.homMk (liftW ≫ pullback.fst Y.hom (f (ε l))) (by
        show (liftW ≫ pullback.fst Y.hom (f (ε l))) ≫ Y.hom =
          pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ f (ε l)
        simp [hliftW, pullback.condition]) with hm'
    have hsieve : Sieve.functorPullback (Over.map (f (ε l))) (Sieve.pullback m' R) ∈
        Scheme.fppfTopology.over (U (ε l)) Wl :=
      (Over.map (f (ε l))).cover_lift _ _
        ((Scheme.fppfTopology.over T).pullback_stable m' hR)
    have hsep : (⟨descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
          (w := show (pullback.fst _ _ ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
              pullback.snd _ _ ≫ f (ε l) from by
            rw [Category.assoc]; exact pullback.condition)
          ((X (ε k)).map (pullback.fst _ _).op (tk k).val)
          (descentOver_map _ _ (tk k).app_val),
        ⟨descentTransportElem_over (hφ_snd := hφ_snd) _ _
          (descentOver_map _ _ (tk k).app_val)⟩⟩ :
        ((TauCeti.overYonedaEquivPresheafOver (U (ε l))).functor.obj
          (Over.mk (π (ε l)))).obj (op Wl)) =
        ((TauCeti.overYonedaEquivPresheafOver (U (ε l))).functor.obj
          (Over.mk (π (ε l)))).map m.op (tk l) := by
      apply (hFk_l _ hsieve).isSeparatedFor.ext
      intro Z' a ha
      apply OverPresheafAux.OverArrows.ext
      have hr_a : R ((Over.map (f (ε l))).map a ≫ m') := ha
      show (X (ε l)).map a.left.op (descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show (pullback.fst _ _ ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
                pullback.snd _ _ ≫ f (ε l) from by
              rw [Category.assoc]; exact pullback.condition)
            ((X (ε k)).map (pullback.fst _ _).op (tk k).val)
            (descentOver_map _ _ (tk k).app_val)) =
          (X (ε l)).map a.left.op ((X (ε l)).map liftW.op (tk l).val)
      set s0l : Z'.left ⟶ pullback (Z'.hom ≫ f (ε l)) (f (ε l)) :=
        pullback.lift (𝟙 Z'.left) Z'.hom (by simp) with hs0l
      have hA : (X (ε l)).map (a.left ≫ liftW).op (tk l).val =
          (X (ε l)).map s0l.op
            ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1 := by
        have hvk := congrArg (fun u => u.val) ((hQ l R hR).valid_glue (hxk' l) _ hr_a)
        have hhom : a.left ≫ liftW =
            s0l ≫ pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε l)) Y.hom (f (ε l))
              ((Over.map (f (ε l))).map a ≫ m').left (𝟙 (U (ε l))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp) := by
          apply pullback.hom_ext
          · simp [hliftW, hs0l, hm', pullback.lift_fst, pullback.lift_snd,
              pullback.condition]
          · simp [hliftW, hs0l, hm', pullback.lift_snd]
            exact Over.w a
        calc (X (ε l)).map (a.left ≫ liftW).op (tk l).val
            = (X (ε l)).map s0l.op ((X (ε l)).map
                (pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε l)) Y.hom (f (ε l))
                  ((Over.map (f (ε l))).map a ≫ m').left (𝟙 (U (ε l))) (𝟙 T)
                  (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp)).op
                (tk l).val) := by
              have hmorph : (X (ε l)).map (a.left ≫ liftW).op =
                  (X (ε l)).map
                    (pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε l)) Y.hom (f (ε l))
                      ((Over.map (f (ε l))).map a ≫ m').left (𝟙 (U (ε l))) (𝟙 T)
                      (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp)).op ≫
                    (X (ε l)).map s0l.op := by
                rw [← Functor.map_comp]
                exact congrArg _ ((congrArg Quiver.Hom.op hhom).trans op_comp)
              exact ConcreteCategory.congr_hom hmorph _
          _ = (X (ε l)).map s0l.op
                ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1 :=
              congrArg ((X (ε l)).map s0l.op) ((hval l _ (tk l)).symm.trans hvk)
      have hRHS : (X (ε l)).map a.left.op ((X (ε l)).map liftW.op (tk l).val) =
          (X (ε l)).map s0l.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1 := by
        calc (X (ε l)).map a.left.op ((X (ε l)).map liftW.op (tk l).val)
            = (X (ε l)).map (liftW.op ≫ a.left.op) (tk l).val :=
              (Functor.map_comp_apply _ _ _ _).symm
          _ = (X (ε l)).map (a.left ≫ liftW).op (tk l).val :=
              congrArg (fun a => (X (ε l)).map a (tk l).val) op_comp.symm
          _ = (X (ε l)).map s0l.op
                ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1 := hA
      set s0k : Z'.left ⟶ pullback (Z'.hom ≫ f (ε l)) (f (ε k)) :=
        pullback.lift (𝟙 Z'.left) (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd Y.hom (f (ε k)))
          (by
            simp only [Category.assoc, pullback.condition, Category.id_comp]
            exact congrArg (· ≫ f (ε l)) (Over.w a).symm) with hs0k
      set τ' : Z'.left ⟶
          pullback (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) :=
        pullback.lift s0k (a.left ≫ pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)))
          (by simp [hs0k, pullback.condition, Over.w a, hWl]) with hτ'
      have hyy2 : (X (ε k)).map (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op (tk k).val =
          (X (ε k)).map s0k.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1 := by
        have hvk := congrArg (fun u => u.val) ((hQ k R hR).valid_glue (hxk' k) _ hr_a)
        have hhom : a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) =
            s0k ≫ pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε k)) Y.hom (f (ε k))
              (((Over.map (f (ε l))).map a ≫ m')).left (𝟙 (U (ε k))) (𝟙 T)
              (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp) := by
          apply pullback.hom_ext
          · simp [hliftW, hs0k, hm', pullback.lift_fst, pullback.lift_snd, pullback.condition]
          · simp [hs0k, hm', pullback.lift_snd]
        calc (X (ε k)).map (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op (tk k).val
            = (X (ε k)).map s0k.op ((X (ε k)).map
                (pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε k)) Y.hom (f (ε k))
                  (((Over.map (f (ε l))).map a ≫ m')).left (𝟙 (U (ε k))) (𝟙 T)
                  (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp)).op
                (tk k).val) := by
              have hmorph : (X (ε k)).map (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op =
                  (X (ε k)).map
                    (pullback.map ((Over.map (f (ε l))).obj Z').hom (f (ε k)) Y.hom (f (ε k))
                      (((Over.map (f (ε l))).map a ≫ m')).left (𝟙 (U (ε k))) (𝟙 T)
                      (by rw [Category.comp_id]; exact (Over.w _).symm) (by simp)).op ≫
                    (X (ε k)).map s0k.op := by
                rw [← Functor.map_comp]
                exact congrArg _ ((congrArg Quiver.Hom.op hhom).trans op_comp)
              exact ConcreteCategory.congr_hom hmorph _
          _ = (X (ε k)).map s0k.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1 :=
              congrArg ((X (ε k)).map s0k.op) ((hval k _ (tk k)).symm.trans hvk)
      have hyyA : (X (ε k)).map a.left.op
            ((X (ε k)).map (pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op
              (tk k).val) =
          (X (ε k)).map (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k))
            (f (ε l))).op (tk k).val := by
        set y : (X (ε k)).obj (op (pullback Y.hom (f (ε k)))) := (tk k).val with hy
        rw [← Functor.map_comp_apply, ← op_comp]
      have hyyB : (X (ε k)).map s0k.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1 =
          (X (ε k)).map τ'.op ((X (ε k)).map
            (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))).op
            ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1) := by
        rw [hτ', ← Functor.map_comp_apply, ← op_comp, pullback.lift_fst]
      calc (X (ε l)).map a.left.op (descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show (pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
                pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ f (ε l) from by
              rw [Category.assoc]; exact pullback.condition)
            ((X (ε k)).map (pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op (tk k).val)
            (descentOver_map _ _ (tk k).app_val))
          = descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show (a.left ≫ (pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd Y.hom (f (ε k)))) ≫ f (ε k) =
                (a.left ≫ pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
              simp only [Category.assoc, pullback.condition])
            ((X (ε k)).map a.left.op ((X (ε k)).map (pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op (tk k).val))
            (descentOver_map _ _ (descentOver_map _ _ (tk k).app_val)) :=
          (descentTransportElem_nat (hφ_nat := hφ_nat) a.left _ _
            (descentOver_map _ _ (tk k).app_val)
            (descentOver_map _ _ (descentOver_map _ _ (tk k).app_val))).symm
        _ = descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show ((a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
                (a.left ≫ pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
              simp only [Category.assoc, pullback.condition])
            ((X (ε k)).map (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))).op (tk k).val)
            (descentOver_map _ _ (tk k).app_val) :=
          descentTransportElem_congr₂ (Category.assoc _ _ _).symm rfl hyyA _ _ _ _
        _ = descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show ((a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ pullback.snd Y.hom (f (ε k))) ≫ f (ε k) =
                (a.left ≫ pullback.snd (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
              simp only [Category.assoc, pullback.condition])
            ((X (ε k)).map s0k.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1)
            (by
              rw [descentOver_map s0k _ ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).2]
              simp [hs0k]) :=
          descentTransportElem_congr₂ rfl rfl hyy2 _ _ _ _
        _ = descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show (τ' ≫ (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)))) ≫ f (ε k) =
                (τ' ≫ pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
              simp only [Category.assoc, pullback.condition])
            ((X (ε k)).map τ'.op ((X (ε k)).map (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))).op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1))
            (descentOver_map _ _ (descentOver_map _ _ ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).2)) :=
          descentTransportElem_congr₂ (by simp [hτ', hs0k, pullback.condition])
            (by simp [hτ', pullback.condition]) hyyB _ _ _ _
        _ = (X (ε l)).map τ'.op (descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
            (w := show ((pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k))) ≫ f (ε k) =
                (pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc]; exact pullback.condition)
            ((X (ε k)).map (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))).op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).1)
            (descentOver_map _ _ ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).2)) :=
          descentTransportElem_nat (hφ_nat := hφ_nat) τ' _ _
            (descentOver_map _ _ ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).2)
            (descentOver_map _ _ (descentOver_map _ _ ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 k).2))
        _ = (X (ε l)).map τ'.op ((X (ε l)).map
            (pullback.lift (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst (Z'.hom ≫ f (ε l)) (f (ε k)))
              (pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition])).op
            ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1) :=
          congrArg ((X (ε l)).map τ'.op) ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).2 k l)
        _ = (X (ε l)).map s0l.op ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1 := by
          have hhom5 : τ' ≫ pullback.lift (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst (Z'.hom ≫ f (ε l)) (f (ε k)))
                (pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]) = s0l := by
            apply pullback.hom_ext
            · simp [hτ', hs0l, pullback.lift_fst]
              exact pullback.lift_fst (𝟙 Z'.left)
                (a.left ≫ pullback.fst (pullback.snd Y.hom (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫
                  pullback.snd Y.hom (f (ε k))) _
            · simp [hτ', hs0l, pullback.lift_snd]
              exact Over.w a
          exact (Functor.map_comp_apply (X (ε l)) (f := (pullback.lift (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst (Z'.hom ≫ f (ε l)) (f (ε k)))
              (pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition])).op) (g := τ'.op)
              (x := ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1)).symm.trans
            ((congrArg (fun t => (X (ε l)).map t
                ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1)
                (op_comp (f := τ') (g := pullback.lift (pullback.fst (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l)) ≫ pullback.fst (Z'.hom ≫ f (ε l)) (f (ε k)))
              (pullback.snd (pullback.snd (Z'.hom ≫ f (ε l)) (f (ε k)) ≫ f (ε k)) (f (ε l))) (by simp [pullback.condition]))).symm).trans
              (congrArg (fun t => (X (ε l)).map t
                ((x ((Over.map (f (ε l))).map a ≫ m') hr_a).1 l).1)
                (congrArg Quiver.Hom.op hhom5)))
        _ = (X (ε l)).map a.left.op ((X (ε l)).map liftW.op (tk l).val) := hRHS.symm
    exact congrArg (fun u => u.val) hsep
  refine ⟨⟨fun k => ⟨(tk k).val, (tk k).app_val⟩, hagree⟩, ?_, ?_⟩
  · intro Z r hr
    apply Subtype.ext
    funext k
    apply Subtype.ext
    have hval := congrArg (fun u => u.val) ((hQ k R hR).valid_glue (hxk' k) r hr)
    simp only [Functor.comp_map, TauCeti.overYonedaEquivPresheafOver_functor_obj_map, OverPresheafAux.OverArrows.map₂_val,
      hmapkind k r, hxk_def] at hval
    exact hval
  · intro t' ht'
    apply Subtype.ext
    funext k
    apply Subtype.ext
    have hsep : tk k = ⟨((t'.1 k).1), ⟨((t'.1 k).2)⟩⟩ := by
      apply (hQ k R hR).isSeparatedFor.ext
      intro Z r hr
      apply OverPresheafAux.OverArrows.ext
      have hvk := congrArg (fun u => u.val) ((hQ k R hR).valid_glue (hxk' k) r hr)
      have hvt := congrArg (fun s => ((s.1 k).1)) (ht' r hr)
      exact hvk.trans (hvt.symm.trans (hval k r ⟨((t'.1 k).1), ⟨((t'.1 k).2)⟩⟩).symm)
    exact (congrArg (fun u => u.val) hsep).symm
/-- **The projection from the glued presheaf to `yoneda.obj T`**, for the Čech presheaf of
`f, X, π, φ, hφ_nat, K, ε`: the first component `q : W ⟶ T` of an element
`(q, s)` of `Over.sigmaPresheaf (cechPresheaf …)`, naturally in `W`. -/
noncomputable def glueProj :
    Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε)) ⟶
      yoneda.obj T where
  app V := ↾fun y => yonedaEquiv (yoneda.map y.1)
  naturality V V' r := by
    ext ⟨h, s⟩
    show yonedaEquiv (yoneda.map (r.unop ≫ h)) = r.unop ≫ yonedaEquiv (yoneda.map h)
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]

include hφ_snd hφ_nat hφ_comp in
/-- Agreement of the transports defining `glueMapApp`, first half (abstract morphisms):
restricting the transport to `a` along `fstW` and transporting to `b` is the direct
transport to `b` of the restriction along `fstW ≫ fstk`. Proof: naturality along `fstW`,
then the cocycle. -/
private theorem glueMapApp_agree_aux1 {V₀ Ak Wkl : Scheme.{u}} {i a b : ι}
    (w : V₀ ⟶ U i) (x : (X i).obj (op V₀))
    (hx : (π i).app (op V₀) x = yonedaEquiv (yoneda.map w))
    (fstk : Ak ⟶ V₀) (sndk : Ak ⟶ U a)
    (h1k : (fstk ≫ w) ≫ f i = sndk ≫ f a)
    (fstW : Wkl ⟶ Ak) (sndW : Wkl ⟶ U b)
    (h2 : (fstW ≫ sndk) ≫ f a = sndW ≫ f b)
    (hfst : ((fstW ≫ fstk) ≫ w) ≫ f i = sndW ≫ f b) :
    descentTransportElem (φ := φ) (w := h2)
        ((X a).map fstW.op
          (descentTransportElem (φ := φ) (w := h1k) ((X i).map fstk.op x)
            (descentOver_map _ _ hx)))
        (descentOver_map _ _ (descentTransportElem_over (hφ_snd := hφ_snd) h1k _
          (descentOver_map _ _ hx))) =
      descentTransportElem (φ := φ) (w := hfst)
        ((X i).map (fstW ≫ fstk).op x) (descentOver_map _ _ hx) := by
  calc descentTransportElem (φ := φ) (w := h2)
          ((X a).map fstW.op
            (descentTransportElem (φ := φ) (w := h1k) ((X i).map fstk.op x)
              (descentOver_map _ _ hx)))
          (descentOver_map _ _ (descentTransportElem_over (hφ_snd := hφ_snd) h1k _
            (descentOver_map _ _ hx)))
      = descentTransportElem (φ := φ) (w := h2)
          (descentTransportElem (φ := φ)
            (w := show ((fstW ≫ fstk) ≫ w) ≫ f i = (fstW ≫ sndk) ≫ f a from by
              simp only [Category.assoc, h1k])
            ((X i).map (fstW ≫ fstk).op x) (descentOver_map _ _ hx))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map _ _ hx)) :=
        descentTransportElem_congr₂ rfl rfl
          ((descentTransportElem_nat (hφ_nat := hφ_nat) fstW h1k
              ((X i).map fstk.op x) (descentOver_map _ _ hx)
              (descentOver_map _ _ (descentOver_map _ _ hx))).symm.trans
            (descentTransportElem_congr₂ (Category.assoc _ _ _).symm rfl
              ((Functor.map_comp_apply (X i) fstk.op fstW.op x).symm.trans
                (congrArg (fun t => (X i).map t x)
                  (show fstk.op ≫ fstW.op = (fstW ≫ fstk).op from op_comp.symm))) _ _ _ _)) _ _ _ _
    _ = descentTransportElem (φ := φ) (w := hfst)
          ((X i).map (fstW ≫ fstk).op x) (descentOver_map _ _ hx) :=
        descentTransportElem_comp (hφ_snd := hφ_snd) (hφ_comp := hφ_comp) _ _ _ _

include hφ_nat in
/-- Agreement of the transports defining `glueMapApp`, second half (abstract morphisms):
the direct transport to `b` of the restriction along `fstW ≫ fstk` is the restriction
along `liftW` of the transport to `b`. Proof: congruence along `liftW ≫ fstl = fstW ≫ fstk`,
composition of restrictions, congruence by associativity and `liftW ≫ smdl = sndW`, then
naturality along `liftW`. -/
private theorem glueMapApp_agree_aux2 {V₀ Ak Al Wkl : Scheme.{u}} {i b : ι}
    (w : V₀ ⟶ U i) (x : (X i).obj (op V₀))
    (hx : (π i).app (op V₀) x = yonedaEquiv (yoneda.map w))
    (fstk : Ak ⟶ V₀) (fstl : Al ⟶ V₀) (smdl : Al ⟶ U b)
    (h1l : (fstl ≫ w) ≫ f i = smdl ≫ f b)
    (fstW : Wkl ⟶ Ak) (sndW : Wkl ⟶ U b) (liftW : Wkl ⟶ Al)
    (hlf : liftW ≫ fstl = fstW ≫ fstk) (hls : liftW ≫ smdl = sndW)
    (hfst : ((fstW ≫ fstk) ≫ w) ≫ f i = sndW ≫ f b)
    (h4 : ((liftW ≫ fstl) ≫ w) ≫ f i = sndW ≫ f b)
    (h5 : ((liftW ≫ (fstl ≫ w)) ≫ f i) = (liftW ≫ smdl) ≫ f b) :
    descentTransportElem (φ := φ) (w := hfst)
        ((X i).map (fstW ≫ fstk).op x) (descentOver_map _ _ hx) =
      (X b).map liftW.op
        (descentTransportElem (φ := φ) (w := h1l) ((X i).map fstl.op x)
          (descentOver_map _ _ hx)) := by
  calc descentTransportElem (φ := φ) (w := hfst)
          ((X i).map (fstW ≫ fstk).op x) (descentOver_map _ _ hx)
      = descentTransportElem (φ := φ) (w := h4)
          ((X i).map (liftW ≫ fstl).op x) (descentOver_map _ _ hx) :=
        descentTransportElem_congr₂ (congrArg (· ≫ w) hlf.symm) rfl
          (congrArg (fun t => (X i).map t.op x) hlf.symm) _ _ _ _
    _ = descentTransportElem (φ := φ) (w := h4)
          ((X i).map liftW.op ((X i).map fstl.op x))
          (show (π i).app (op Wkl) ((X i).map liftW.op ((X i).map fstl.op x)) =
              yonedaEquiv (yoneda.map ((liftW ≫ fstl) ≫ w)) from by
            rw [Category.assoc]; exact descentOver_map _ _ (descentOver_map _ _ hx)) :=
        descentTransportElem_congr₂ rfl rfl
          ((congrArg (fun t => (X i).map t x)
              (show (liftW ≫ fstl).op = fstl.op ≫ liftW.op from op_comp)).trans
            (Functor.map_comp_apply (X i) fstl.op liftW.op x)) _ _ _ _
    _ = descentTransportElem (φ := φ) (w := h5)
          ((X i).map liftW.op ((X i).map fstl.op x))
          (descentOver_map _ _ (descentOver_map _ _ hx)) :=
        descentTransportElem_congr₂ (Category.assoc _ _ _) hls.symm rfl _ _ _ _
    _ = (X b).map liftW.op
          (descentTransportElem (φ := φ) (w := h1l) ((X i).map fstl.op x)
            (descentOver_map _ _ hx)) :=
        descentTransportElem_nat (hφ_nat := hφ_nat) liftW h1l
          ((X i).map fstl.op x) (descentOver_map _ _ hx)
          (descentOver_map _ _ (descentOver_map _ _ hx))

include hφ_snd hφ_nat hφ_comp in
/-- The value of the glueing map `a i` at `x ∈ X i (W)`: `⟨w ≫ f i, k ↦ transport of `x`
restricted to `pullback (w ≫ f i) (f (ε k))`⟩`, where `w = (π i) x`. -/
private noncomputable def glueMapApp (i : ι) (W : Schemeᵒᵖ) (x : (X i).obj W) :
    (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
      (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W := by
  set w := (π i).app W x with hw
  set pbk : K → Scheme.{u} := fun k => pullback (w ≫ f i) (f (ε k)) with hpbk
  set fstk : ∀ k, pbk k ⟶ W.unop := fun k => pullback.fst (w ≫ f i) (f (ε k)) with hfstk
  set sndk : ∀ k, pbk k ⟶ U (ε k) := fun k => pullback.snd (w ≫ f i) (f (ε k)) with hsndk
  set Wkl : K → K → Scheme.{u} :=
    fun k l => pullback (sndk k ≫ f (ε k)) (f (ε l)) with hWkl
  set fstW : ∀ k l, Wkl k l ⟶ pbk k := fun k l => pullback.fst _ _ with hfstW
  set sndW : ∀ k l, Wkl k l ⟶ U (ε l) := fun k l => pullback.snd _ _ with hsndW
  have key : ∀ k l : K, (fstW k l ≫ fstk k) ≫ (w ≫ f i) = sndW k l ≫ f (ε l) :=
    fun k l => (Category.assoc _ _ _).trans
      ((congrArg (fstW k l ≫ ·) pullback.condition).trans pullback.condition)
  set liftW : ∀ k l, Wkl k l ⟶ pbk l :=
    fun k l => pullback.lift (fstW k l ≫ fstk k) (sndW k l) (key k l) with hliftW
  have hfst : ∀ k l : K, ((fstW k l ≫ fstk k) ≫ w) ≫ f i = sndW k l ≫ f (ε l) :=
    fun k l => (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fstW k l ≫ ·)
          (show fstk k ≫ (w ≫ f i) = sndk k ≫ f (ε k) from pullback.condition)).trans
        (show fstW k l ≫ (sndk k ≫ f (ε k)) = sndW k l ≫ f (ε l) from pullback.condition)))
  have h4 : ∀ k l : K, ((liftW k l ≫ fstk l) ≫ w) ≫ f i = sndW k l ≫ f (ε l) :=
    fun k l => (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (liftW k l ≫ ·)
          (show fstk l ≫ (w ≫ f i) = sndk l ≫ f (ε l) from pullback.condition)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f (ε l))
            (show liftW k l ≫ sndk l = sndW k l from pullback.lift_snd _ _ _)))))
  have h5 : ∀ k l : K, ((liftW k l ≫ (fstk l ≫ w)) ≫ f i) =
      (liftW k l ≫ sndk l) ≫ f (ε l) :=
    fun k l => (Category.assoc _ _ _).trans
      ((congrArg (liftW k l ≫ ·)
          ((Category.assoc _ _ _).trans
            (show fstk l ≫ (w ≫ f i) = sndk l ≫ f (ε l) from pullback.condition))).trans
        (Category.assoc _ _ _).symm)
  refine ⟨w ≫ f i, ⟨fun k => ⟨?_, ?_⟩, ?_⟩⟩
  · exact descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
      (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from by
        simp only [hfstk, hsndk, Category.assoc, pullback.condition])
      ((X i).map (fstk k).op x)
      (descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm)
  · exact descentTransportElem_over (hφ_snd := hφ_snd) _ _
      (descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm)
  · intro k l
    exact (glueMapApp_agree_aux1 (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp)
      w x (yonedaEquiv_yoneda_map w).symm (fstk k) (sndk k)
      ((Category.assoc _ _ _).trans pullback.condition) (fstW k l) (sndW k l)
      ((Category.assoc _ _ _).trans pullback.condition) (hfst k l)).trans
      (glueMapApp_agree_aux2 (hφ_nat := hφ_nat)
        w x (yonedaEquiv_yoneda_map w).symm (fstk k) (fstk l) (sndk l)
        ((Category.assoc _ _ _).trans pullback.condition) (fstW k l) (sndW k l) (liftW k l)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hfst k l) (h4 k l) (h5 k l))

include hφ_snd hφ_nat hφ_comp in
private theorem glueMap_naturality_aux {W W' : Schemeᵒᵖ} (i : ι) (r : W ⟶ W')
    (x : (X i).obj W) :
    glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W' ((X i).map r x) =
      (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
        (hφ_nat := hφ_nat) (K := K) (ε := ε))).map r
        (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x) := by
  set w := (π i).app W x with hw
  set w' := (π i).app W' ((X i).map r x) with hw'
  have hwrel : w' = r.unop ≫ w := by
    show (π i).app W' ((X i).map r.unop.op x) = r.unop ≫ w
    rw [descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm, yonedaEquiv_yoneda_map]
  have h1 : w' ≫ f i = r.unop ≫ (w ≫ f i) := by rw [hwrel, Category.assoc]
  have hcastval : ∀ {q1 q2 : W'.unop ⟶ T} (h : q1 = q2)
      (s : cechSection (f := f) (X := X) (π := π) (φ := φ) (K := K) (ε := ε) q2) (k : K),
      ((cast (congrArg (fun q => cechSection (f := f) (X := X) (π := π) (φ := φ) (K := K)
        (ε := ε) q) h.symm) s).1 k).1 =
        cast (congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h.symm)
          ((s.1 k).1) := by
    intro q1 q2 h s k
    subst h
    rfl
  set fstk : ∀ k, pullback (w ≫ f i) (f (ε k)) ⟶ W.unop :=
    fun k => pullback.fst (w ≫ f i) (f (ε k)) with hfstk
  set sndk : ∀ k, pullback (w ≫ f i) (f (ε k)) ⟶ U (ε k) :=
    fun k => pullback.snd (w ≫ f i) (f (ε k)) with hsndk
  set fstk' : ∀ k, pullback (w' ≫ f i) (f (ε k)) ⟶ W'.unop :=
    fun k => pullback.fst (w' ≫ f i) (f (ε k)) with hfstk'
  set sndk' : ∀ k, pullback (w' ≫ f i) (f (ε k)) ⟶ U (ε k) :=
    fun k => pullback.snd (w' ≫ f i) (f (ε k)) with hsndk'
  set Pk : ∀ k, pullback (w' ≫ f i) (f (ε k)) ⟶ pullback (w ≫ f i) (f (ε k)) :=
    fun k => pullback.map (w' ≫ f i) (f (ε k)) (w ≫ f i) (f (ε k)) r.unop
      (𝟙 (U (ε k))) (𝟙 T)
      (by rw [Category.comp_id, hwrel, Category.assoc]) (by simp) with hPk
  have hcomp : ∀ k, descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show ((fstk' k ≫ w') ≫ f i) = (sndk' k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition) (((X i).map (fstk' k).op ((X i).map r.unop.op x))) ((descentOver_map _ _ (yonedaEquiv_yoneda_map w').symm)) =
      (X (ε k)).map (Pk k).op
        (descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition) (((X i).map (fstk k).op x)) ((descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm))) := by
    intro k
    calc descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show ((fstk' k ≫ w') ≫ f i) = (sndk' k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition) (((X i).map (fstk' k).op ((X i).map r.unop.op x))) ((descentOver_map _ _ (yonedaEquiv_yoneda_map w').symm))
        = descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
          (w := show ((Pk k ≫ (fstk k ≫ w)) ≫ f i) = ((Pk k ≫ sndk k)) ≫ f (ε k) from by
            simp only [hPk, hfstk, hsndk, Category.assoc, pullback.condition])
          ((X i).map (Pk k).op
            ((X i).map (fstk k).op x))
          (descentOver_map _ _ (descentOver_map _ _
            (yonedaEquiv_yoneda_map w).symm)) :=
        descentTransportElem_congr₂ (g₁ := fstk' k ≫ w') (g₂ := Pk k ≫ (fstk k ≫ w)) (y₁ := ((X i).map (fstk' k).op ((X i).map r.unop.op x))) (y₂ := ((X i).map (Pk k).op ((X i).map (fstk k).op x)))
          (h₁ := sndk' k) (h₂ := Pk k ≫ sndk k) ((congrArg (f := fun x => fstk' k ≫ x) (a₁ := w') (a₂ := r.unop ≫ w) hwrel).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ w) (pullback.lift_fst _ _ _).symm).trans
                (Category.assoc _ _ _)))) (pullback.lift_snd (fstk' k ≫ r.unop) (sndk' k) ((Category.assoc _ _ _).trans ((congrArg (fstk' k ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f i) hwrel).symm)).trans pullback.condition))).symm
          (by rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]; exact congrArg (fun a => (X i).map a.op x) (pullback.lift_fst (fstk' k ≫ r.unop) (sndk' k) ((Category.assoc _ _ _).trans ((congrArg (fstk' k ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f i) hwrel).symm)).trans pullback.condition))).symm) _ _ _ _
      _ = (X (ε k)).map (Pk k).op
          (descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition) (((X i).map (fstk k).op x)) ((descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm))) :=
        descentTransportElem_nat (hφ_nat := hφ_nat) (Pk k)
          (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition)
          ((X i).map (fstk k).op x) (descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm)
          (descentOver_map _ _ (descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm))
  have hcomp_eq : (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W'
        ((X i).map r x)).2 =
      cast (congrArg (fun q => cechSection (f := f) (X := X) (π := π) (φ := φ) (K := K)
        (ε := ε) q) h1.symm)
        ((Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
          (hφ_nat := hφ_nat) (K := K) (ε := ε))).map r
          (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x)).2 := by
    apply Subtype.ext
    funext k
    apply Subtype.ext
    rw [eq_comm]
    refine Eq.trans (hcastval h1 _ k) ?_
    exact cast_eq_iff_heq.mpr (by
      congr 1
      · show (X (ε k)).obj (op (pullback (r.unop ≫ (w ≫ f i)) (f (ε k)))) =
          (X (ε k)).obj (op (pullback (w' ≫ f i) (f (ε k))))
        exact congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1.symm
      · generalize hq2 : r.unop ≫ (w ≫ f i) = q2
        generalize hq1 : (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W'
            ((X i).map r x)).1 = q1
        have hqq : q1 = q2 := hq1.symm.trans (h1.trans hq2)
        subst hqq
        apply heq_of_eq
        congr 1
      · have hh := (hcomp k).symm
        simp only [hfstk', hsndk', hfstk, hsndk, hPk] at hh
        have hA : (((Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
              (hφ_nat := hφ_nat) (K := K) (ε := ε))).map r
            (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
              (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x)).snd.1 k).1 =
            (X (ε k)).map (pullback.map (r.unop ≫ (w ≫ f i)) (f (ε k)) (w ≫ f i)
              (f (ε k)) r.unop (𝟙 (U (ε k))) (𝟙 T) (by simp) (by simp)).op
              (descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
                (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from
                  (Category.assoc _ _ _).trans pullback.condition)
                (((X i).map (fstk k).op x))
                ((descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm))) := rfl
        conv_lhs => whnf
        have h1π : ((ConcreteCategory.hom ((π i).app W')) ((ConcreteCategory.hom ((X i).map r)) x) ≫ f i) =
            r.unop ≫ ((ConcreteCategory.hom ((π i).app W)) x ≫ f i) :=
          (congrArg (· ≫ f i) hwrel).trans (Category.assoc _ _ _)
        refine (Subtype.heq_iff_coe_heq (congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1.symm) ?_).mpr ?_
        · congr 1
          simp only [glueMapApp]
          exact congr_arg_heq (fun q => fun x : (X (ε k)).obj (op (pullback q (f (ε k)))) => (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))) h1π.symm
        · simp only [glueMapApp]
          refine HEq.trans (b := (X (ε k)).map (pullback.map (w' ≫ f i) (f (ε k)) (w ≫ f i) (f (ε k)) r.unop (𝟙 (U (ε k))) (𝟙 T) (by rw [Category.comp_id, hwrel, Category.assoc]) (by simp)).op (descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show ((fstk k ≫ w) ≫ f i) = (sndk k) ≫ f (ε k) from (Category.assoc _ _ _).trans pullback.condition) (((X i).map (fstk k).op x)) ((descentOver_map _ _ (yonedaEquiv_yoneda_map w).symm)))) ?_ ?_
          · congr 1
            congr 1
            exact congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1π.symm
            funext x_1
            exact congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1.symm
            congr 1
            exact congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1.symm
            congr 1
            exact congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) h1π.symm
            congr 1
            congr 1
            exact congrArg (fun q => pullback q (f (ε k))) h1π.symm
            congr 1
            congr 1
            exact h1π.symm
            congr 1
            exact h1π.symm
            exact proof_irrel_heq _ _
            exact proof_irrel_heq _ _
          · refine HEq.trans (heq_of_eq hh) ?_
            exact heq_of_eq (descentTransportElem_congr₂ rfl rfl rfl _ _ _ _))
  refine Sigma.ext_iff.mpr ⟨h1, ?_⟩
  exact (heq_of_eq hcomp_eq).trans (cast_heq _ _)

include hφ_snd hφ_comp in
/-- **The glueing maps `a i : X i ⟶ Y`** for every `i : ι` (not only `i = ε k`), where
`Y = Over.sigmaPresheaf (cechPresheaf …)` for `f, X, π, φ` satisfying `hφ_snd`, `hφ_nat`,
`hφ_comp` and the selected small subfamily `ε : K → ι`: an element `x ∈ X i (W)` over
`w : W ⟶ U i` (via `π i`) goes to `⟨w ≫ f i, k ↦ transport along φ of `x` restricted to
`pullback (w ≫ f i) (f (ε k))`, lying over the second projection⟩`, a Čech section over
`w ≫ f i`. Naturality is `glueMap_naturality_aux`. -/
noncomputable def glueMap (i : ι) :
    X i ⟶ (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
        (hφ_nat := hφ_nat) (K := K) (ε := ε))) where
  app W := ↾fun x => glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x
  naturality W W' r := by
    ext x
    exact glueMap_naturality_aux (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) i r x

/-- Transport along `q` commutes with cast over an equality of base morphisms:
casting a transported element along `h : q₁ = q₂` is transporting the cast element.
Proof by `Eq.rec` on `h`. -/
private theorem cast_descentTransportElem {V : Scheme.{u}} {a b : ι} (w₀ : V ⟶ U a)
    {q₁ q₂ : V ⟶ T} (hw : w₀ ≫ f a = q₁) (h : q₁ = q₂) (z : (X a).obj (op (pullback q₁ (f b))))
    (hz : (π a).app _ z = yonedaEquiv (yoneda.map (pullback.fst q₁ (f b) ≫ w₀))) :
    cast (congrArg (fun q => (X b).obj (op (pullback q (f b)))) h)
        (descentTransportElem (φ := φ)
          (w := show ((pullback.fst q₁ (f b) ≫ w₀) ≫ f a) =
              pullback.snd q₁ (f b) ≫ f b from
            (Category.assoc _ _ _).trans ((congrArg _ hw).trans pullback.condition)) z hz) =
      descentTransportElem (φ := φ)
        (w := show ((pullback.fst q₂ (f b) ≫ w₀) ≫ f a) =
            pullback.snd q₂ (f b) ≫ f b from
          (Category.assoc _ _ _).trans ((congrArg _ (hw.trans h)).trans pullback.condition))
        (cast (congrArg (fun q => (X a).obj (op (pullback q (f b)))) h) z)
        (by subst h; exact hz) :=
  (Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift
      (cast (congrArg (fun q => (X b).obj (op (pullback q (f b)))) h')
          (descentTransportElem (φ := φ)
            (w := show ((pullback.fst q₁ (f b) ≫ w₀) ≫ f a) =
                pullback.snd q₁ (f b) ≫ f b from
              (Category.assoc _ _ _).trans ((congrArg _ hw).trans pullback.condition)) z hz) =
        descentTransportElem (φ := φ)
          (w := show ((pullback.fst qR' (f b) ≫ w₀) ≫ f a) =
              pullback.snd qR' (f b) ≫ f b from
            (Category.assoc _ _ _).trans ((congrArg _ (hw.trans h')).trans pullback.condition))
          (cast (congrArg (fun q => (X a).obj (op (pullback q (f b)))) h') z)
          (by subst h'; exact hz))))
    (ULift.up (PLift.up (by
      exact descentTransportElem_congr₂ rfl rfl rfl _ _ _ _))) h).down.down

/-- Source-form variant of `cast_descentTransportElem`: the pullback is over the
source index. -/
private theorem cast_descentTransportElem' {V : Scheme.{u}} {a b : ι} (w₀ : V ⟶ U b)
    {q₁ q₂ : V ⟶ T} (hw : w₀ ≫ f b = q₁) (h : q₁ = q₂) (z : (X a).obj (op (pullback q₁ (f a))))
    (hz : (π a).app _ z = yonedaEquiv (yoneda.map (pullback.snd q₁ (f a)))) :
    cast (congrArg (fun q => (X b).obj (op (pullback q (f a)))) h)
        (descentTransportElem (φ := φ)
          (w := show (pullback.snd q₁ (f a) ≫ f a) =
              (pullback.fst q₁ (f a) ≫ w₀) ≫ f b from
            pullback.condition.symm.trans
              ((congrArg _ hw.symm).trans (Category.assoc _ _ _).symm)) z hz) =
      descentTransportElem (φ := φ)
        (w := show (pullback.snd q₂ (f a) ≫ f a) =
            (pullback.fst q₂ (f a) ≫ w₀) ≫ f b from
          pullback.condition.symm.trans
            ((congrArg _ (hw.trans h).symm).trans (Category.assoc _ _ _).symm))
        (cast (congrArg (fun q => (X a).obj (op (pullback q (f a)))) h) z)
        (by subst h; exact hz) :=
  (Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift
      (cast (congrArg (fun q => (X b).obj (op (pullback q (f a)))) h')
          (descentTransportElem (φ := φ)
            (w := show (pullback.snd q₁ (f a) ≫ f a) =
                (pullback.fst q₁ (f a) ≫ w₀) ≫ f b from
              pullback.condition.symm.trans
                ((congrArg _ hw.symm).trans (Category.assoc _ _ _).symm)) z hz) =
        descentTransportElem (φ := φ)
          (w := show (pullback.snd qR' (f a) ≫ f a) =
              (pullback.fst qR' (f a) ≫ w₀) ≫ f b from
            pullback.condition.symm.trans
              ((congrArg _ (hw.trans h').symm).trans (Category.assoc _ _ _).symm))
          (cast (congrArg (fun q => (X a).obj (op (pullback q (f a)))) h') z)
          (by subst h'; exact hz))))
    (ULift.up (PLift.up (by
      exact descentTransportElem_congr₂ rfl rfl rfl _ _ _ _))) h).down.down

/-- Casting a restriction along `pullback.fst` across `h : q₁ = q₂` is restriction
along the other first projection. Proof by `Eq.rec` on `h`. -/
private theorem cast_map_pullback_fst {V : Scheme.{u}} {j : ι} {q₁ q₂ : V ⟶ T}
    (h : q₁ = q₂) (x : (X j).obj (op V)) :
    cast (congrArg (fun q => (X j).obj (op (pullback q (f j)))) h)
        ((X j).map (pullback.fst q₁ (f j)).op x) =
      (X j).map (pullback.fst q₂ (f j)).op x :=
  (Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift
      (cast (congrArg (fun q => (X j).obj (op (pullback q (f j)))) h')
          ((X j).map (pullback.fst q₁ (f j)).op x) =
        (X j).map (pullback.fst qR' (f j)).op x)))
    (ULift.up (PLift.up rfl)) h).down.down

/-- Casting a restriction along `pullback.fst` across `h : q₁ = q₂`, with the
second pullback leg over a different index than the restricted presheaf. -/
private theorem cast_map_pullback_fst₂ {V : Scheme.{u}} {j l : ι} {q₁ q₂ : V ⟶ T}
    (h : q₁ = q₂) (x : (X j).obj (op V)) :
    cast (congrArg (fun q => (X j).obj (op (pullback q (f l)))) h)
        ((X j).map (pullback.fst q₁ (f l)).op x) =
      (X j).map (pullback.fst q₂ (f l)).op x := by
  subst h
  rfl

/-- Casting a restriction along `pullback.lift` from `pullback q₁` to `pullback q₂`
along `h : q₁ = q₂` is the identity. Proof by `Eq.rec` on `h`. -/
private theorem cast_map_pullback_lift {V : Scheme.{u}} {j : ι} {q₁ q₂ : V ⟶ T}
    (h : q₁ = q₂) (y : (X j).obj (op (pullback q₂ (f j)))) :
    cast (congrArg (fun q => (X j).obj (op (pullback q (f j)))) h)
        ((X j).map (pullback.lift (pullback.fst q₁ (f j)) (pullback.snd q₁ (f j))
          (by rw [← h]; exact pullback.condition)).op y) = y := by
  subst h
  have hl : ∀ hproof : pullback.fst q₁ (f j) ≫ q₁ = pullback.snd q₁ (f j) ≫ f j,
      pullback.lift (pullback.fst q₁ (f j)) (pullback.snd q₁ (f j)) hproof = 𝟙 _ := by
    intro hproof
    apply pullback.hom_ext <;> simp
  show (X j).map (pullback.lift (pullback.fst q₁ (f j)) (pullback.snd q₁ (f j))
    pullback.condition).op y = y
  rw [hl]
  simp

/-- Casting a Čech family componentwise: application after cast is cast of the
component. Proof by `Eq.rec` on the equality. -/
private theorem cast_cech_apply {V : Scheme.{u}} {q₁ q₂ : V ⟶ T} (h : q₁ = q₂)
    (s : ∀ k : K, {x : (X (ε k)).obj (op (pullback q₁ (f (ε k)))) //
      (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q₁ (f (ε k))))})
    (l : K) :
    ((cast (congrArg (fun q => ∀ k : K, {x : (X (ε k)).obj (op (pullback q (f (ε k)))) //
        (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) h) s) l).1 =
      cast (congrArg (fun q => (X (ε l)).obj (op (pullback q (f (ε l))))) h) (s l).1 :=
  (Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift
      ((((cast (congrArg (fun q => ∀ k : K, {x : (X (ε k)).obj (op (pullback q (f (ε k)))) //
          (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) h') s) l).1) =
        cast (congrArg (fun q => (X (ε l)).obj (op (pullback q (f (ε l))))) h') (s l).1)))
    (ULift.up (PLift.up rfl)) h).down.down

include hφ_snd hφ_comp hφ_id in
/-- Transport forth and back is the identity: the cocycle plus the diagonal give
an involution. -/
private theorem descentTransportElem_involutive {V : Scheme.{u}} {a b : ι}
    {g : V ⟶ U a} {h : V ⟶ U b} (w₁ : g ≫ f a = h ≫ f b) (w₂ : h ≫ f b = g ≫ f a)
    (x : (X a).obj (op V)) (hx : (π a).app _ x = yonedaEquiv (yoneda.map g)) :
    descentTransportElem (φ := φ) w₂ (descentTransportElem (φ := φ) w₁ x hx)
        (descentTransportElem_over (hφ_snd := hφ_snd) w₁ x hx) = x :=
  (descentTransportElem_comp (hφ_snd := hφ_snd) (hφ_comp := hφ_comp) w₁ w₂ x hx).trans
    ((descentTransportElem_congr₂ rfl rfl rfl _ _ _ _).trans
      (descentTransportElem_id (hφ_id := hφ_id) x hx))
include hφ_snd hφ_nat hφ_comp hφ_id in
/-- Uniqueness in `glueMap_isPullback`: two elements of `X i (W)` with the same image in the
glued presheaf and over the same point of `U i` agree, by separatedness of `X i` along the
covering obtained by pulling back the small subfamily covering. -/
private theorem glueMap_isPullback_unique
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i))
    (hK : Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k)) ∈ Scheme.fppfTopology T)
    (i : ι) {W : Schemeᵒᵖ} {x₁ x₂ : (X i).obj W}
    (ht : (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x₁ = (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x₂)
    (hl : (π i).app W x₁ = (π i).app W x₂) : x₁ = x₂ := by
  have hSgen : ∀ w : W.unop ⟶ U i,
      Sieve.ofArrows (fun k => pullback (w ≫ f i) (f (ε k)))
          (fun k => pullback.fst (w ≫ f i) (f (ε k))) ∈ Scheme.fppfTopology W.unop := by
    intro w
    rw [Sieve.ofArrows_eq_pullback_of_isPullback _ (fun k => IsPullback.of_hasPullback _ _)]
    exact GrothendieckTopology.pullback_stable Scheme.fppfTopology (w ≫ f i) hK
  set w : W.unop ⟶ U i := (π i).app W x₁ with hwdef
  have hS := hSgen w
  have hx₁ : (π i).app W x₁ = yonedaEquiv (yoneda.map w) := by
    rw [yonedaEquiv_yoneda_map, hwdef]
  have hx₂ : (π i).app W x₂ = yonedaEquiv (yoneda.map w) := by
    rw [← hl]; exact hx₁
  have hcomp₁ : ∀ k : K,
      ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
          (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₁).2.1 k).1 =
        descentTransportElem (φ := φ)
          (w := show ((pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
              pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) from
            (Category.assoc _ _ _).trans pullback.condition)
          ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₁)
          (descentOver_map _ _ hx₁) := by
    intro k
    simp only [glueMapApp]
    exact descentTransportElem_congr₂ rfl rfl rfl _ _ _ _
  have hcomp₂ : ∀ k : K,
      ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
          (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₂).2.1 k).1 =
        descentTransportElem (φ := φ)
          (w := show ((pullback.fst ((π i).app W x₂ ≫ f i) (f (ε k)) ≫
              ((π i).app W x₂)) ≫ f i) =
              pullback.snd ((π i).app W x₂ ≫ f i) (f (ε k)) ≫ f (ε k) from
            (Category.assoc _ _ _).trans pullback.condition)
          ((X i).map (pullback.fst ((π i).app W x₂ ≫ f i) (f (ε k))).op x₂)
          (descentOver_map _ _ (show (π i).app W x₂ =
            yonedaEquiv (yoneda.map (((π i).app W x₂))) from
            (yonedaEquiv_yoneda_map _).symm)) := by
    intro k
    simp only [glueMapApp]
  have hfsteq : (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₁).1 =
      (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₂).1 :=
    congrArg Sigma.fst ht
  have htr : ∀ k : K,
      descentTransportElem (φ := φ)
          (w := show ((pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
              pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) from
            (Category.assoc _ _ _).trans pullback.condition)
          ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₁)
          (descentOver_map _ _ hx₁) =
        descentTransportElem (φ := φ)
          (w := show ((pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
              pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) from
            (Category.assoc _ _ _).trans pullback.condition)
          ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₂)
          (descentOver_map _ _ hx₂) := by
    intro k
    have hcast2 : ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₁).2.1 k).1 =
        cast (congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k))))) hfsteq.symm)
          ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₂).2.1 k).1 := by
      have hheq : HEq ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₁).2.1)
          ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₂).2.1) := by
        show HEq (((glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x₁).2.1)
          (((glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x₂).2.1)
        rw [ht]
      have hcastfam : cast (congrArg (fun q => ∀ k : K,
            {x : (X (ε k)).obj (op (pullback q (f (ε k)))) //
              (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) hfsteq.symm)
          ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₂).2.1) =
          ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x₁).2.1) :=
        (Equiv.cast_eq_iff_heq _).mpr hheq.symm
      have h := cast_cech_apply hfsteq.symm ((glueMapApp (f := f) (X := X) (π := π) (φ := φ)
        (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε)
        i W x₂).2.1) k
      rw [hcastfam] at h
      exact h
    rw [← hcomp₁ k, hcast2, hcomp₂ k]
    have hfsteq' : ((π i).app W x₂) ≫ f i = w ≫ f i := by
      have h := hfsteq.symm
      simp only [glueMapApp] at h
      exact h
    refine (cast_descentTransportElem ((π i).app W x₂) rfl hfsteq.symm _
      (descentOver_map _ _ (yonedaEquiv_yoneda_map _).symm)).trans
      (descentTransportElem_congr₂
        (congrArg (fun t => pullback.fst (w ≫ f i) (f (ε k)) ≫ t) hl.symm) rfl
        (cast_map_pullback_fst₂ hfsteq' x₂) _ _ _ _)
  have hrestr : ∀ k : K, (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₁ =
      (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₂ := by
    intro k
    calc (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₁
        = descentTransportElem (φ := φ)
            (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
                (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
              pullback.condition.symm.trans (Category.assoc _ _ _).symm)
            (descentTransportElem (φ := φ)
              (w := show ((pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
                  pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) from
                (Category.assoc _ _ _).trans pullback.condition)
              ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₁) (descentOver_map _ _ hx₁))
            (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map _ _ hx₁)) :=
          (descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
            (hφ_id := hφ_id) _ _ _ _).symm
      _ = descentTransportElem (φ := φ)
            (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
                (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
              pullback.condition.symm.trans (Category.assoc _ _ _).symm)
            (descentTransportElem (φ := φ)
              (w := show ((pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
                  pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) from
                (Category.assoc _ _ _).trans pullback.condition)
              ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₂) (descentOver_map _ _ hx₂))
            (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map _ _ hx₂)) :=
          descentTransportElem_congr₂ rfl rfl (htr k) _ _ _ _
      _ = (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x₂ :=
          descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
            (hφ_id := hφ_id) _ _ _ _
  apply ((hX i) _ hS).isSeparatedFor.ext
  intro Y g hg
  obtain ⟨k, α, rfl⟩ := ((Sieve.mem_ofArrows_iff
    (fun k => pullback (w ≫ f i) (f (ε k))) (fun k => pullback.fst (w ≫ f i) (f (ε k))) g).mp hg)
  simp only [op_comp, Functor.map_comp_apply]
  exact congrArg ((X i).map α.op) (hrestr k)

include hφ_snd in
/-- Transport of a double restriction along `θ ≫ r = a ≫ s`, for two transports
over `h` whose source morphisms differ by that equality. -/
private theorem descentTransportElem_map_trans {V V' W W' : Scheme.{u}} {i k : ι}
    {g₀ : V ⟶ U i} {g₀' : W ⟶ U i} {h : V' ⟶ U k}
    (a : V' ⟶ V) (s : V ⟶ W) (θ : V' ⟶ W') (r : W' ⟶ W) (hr : θ ≫ r = a ≫ s)
    (hg : a ≫ g₀ = θ ≫ (r ≫ g₀'))
    (w₁ : (a ≫ g₀) ≫ f i = h ≫ f k) (w₂ : (θ ≫ (r ≫ g₀')) ≫ f i = h ≫ f k)
    {x : (X i).obj (op W)}
    (hx₁ : (π i).app _ ((X i).map s.op x) = yonedaEquiv (yoneda.map g₀))
    (hx₂ : (π i).app _ x = yonedaEquiv (yoneda.map g₀')) :
    descentTransportElem (φ := φ) w₁ ((X i).map a.op ((X i).map s.op x))
        (descentOver_map a _ hx₁) =
      descentTransportElem (φ := φ) w₂ ((X i).map θ.op ((X i).map r.op x))
        (descentOver_map θ _ (descentOver_map r _ hx₂)) := by
  have helem : (X i).map a.op ((X i).map s.op x) = (X i).map θ.op ((X i).map r.op x) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hr]
  exact descentTransportElem_congr₂ hg rfl helem _ _ _ _


include hφ_snd hφ_nat hφ_comp hφ_id in
/-- The right-hand transport simplification in
`glueMap_isPullback_exists_key_transport` (the `hRHS` step), split out with
abstract arguments so each declaration stays under the heartbeat limit. -/
private theorem glueMap_isPullback_exists_key_transport_rhs {W : Schemeᵒᵖ} {i : ι}
    (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    {Z : Scheme.{u}} {k l : K} (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)))
    (hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)))
    :
    descentTransportElem (φ := φ)
        (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])

        ((X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
        (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
      pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l))) (descentOver_map b _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l)))) =
      (X (ε l)).map (b ≫ mk l).op (y.2.1 l).1 := by
  calc descentTransportElem (φ := φ)
        (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])

        ((X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
      (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
    pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l))) (descentOver_map b _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l))))
      = descentTransportElem (φ := φ)
          (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
              (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])

          (descentTransportElem (φ := φ)
            (w := show (b ≫ pullback.snd (w ≫ f i) (f (ε l))) ≫ f (ε l) =
                (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i from by
              simp only [Category.assoc, ← pullback.condition])
            ((X (ε l)).map b.op ((X (ε l)).map (mk l).op (y.2.1 l).1)) (descentOver_map b _ (hrk l)))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map b _ (hrk l))) := by
        congr 1
        exact (descentTransportElem_nat (hφ_nat := hφ_nat) b _ _ _ _).symm
    _ = descentTransportElem (φ := φ)
          (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
              (b ≫ pullback.snd (w ≫ f i) (f (ε l))) ≫ f (ε l) from by
            simp only [Category.assoc, ← pullback.condition])
          (descentTransportElem (φ := φ)
            (w := show (b ≫ pullback.snd (w ≫ f i) (f (ε l))) ≫ f (ε l) =
                (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i from by
              simp only [Category.assoc, ← pullback.condition])
            ((X (ε l)).map b.op ((X (ε l)).map (mk l).op (y.2.1 l).1)) (descentOver_map b _ (hrk l)))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map b _ (hrk l))) :=
        descentTransportElem_congr₂ rfl
          (hθ_snd.trans (congrArg (b ≫ ·) (hmk_snd l))) rfl _ _ _ _
    _ = (X (ε l)).map b.op ((X (ε l)).map (mk l).op (y.2.1 l).1) :=
        descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
          (hφ_id := hφ_id) _ _ _ _
    _ = (X (ε l)).map (b ≫ mk l).op (y.2.1 l).1 := by
        show (X (ε l)).map b.op ((X (ε l)).map (mk l).op (y.2.1 l).1) = _
        rw [← Functor.map_comp_apply, ← op_comp]

include hφ_snd hφ_nat hφ_comp hφ_id in
/-- One cocycle (`descentTransportElem_comp`) step in
`glueMap_isPullback_exists_key_transport`, split out so each declaration stays
under the heartbeat limit. -/
private theorem glueMap_isPullback_exists_key_transport_comp {W : Schemeᵒᵖ} {i : ι}
    (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
    (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)))
    (hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)))
    (hab : a ≫ pullback.fst (w ≫ f i) (f (ε k)) =
      b ≫ pullback.fst (w ≫ f i) (f (ε l))) :
    descentTransportElem (φ := φ)
        (w := show (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
          rw [← Category.assoc a, ← Category.assoc b, hab])
        (descentTransportElem (φ := φ)
          (w := show (a ≫ pullback.snd (w ≫ f i) (f (ε k))) ≫ f (ε k) =
              (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i from by
            simp only [Category.assoc, ← pullback.condition])
          ((X (ε k)).map a.op ((X (ε k)).map (mk k).op (y.2.1 k).1))
          (descentOver_map a _ (hrk k)))
        (descentTransportElem_over (hφ_snd := hφ_snd) _ _
          (descentOver_map a _ (hrk k))) =
      descentTransportElem (φ := φ)
        (w := show (a ≫ pullback.snd (w ≫ f i) (f (ε k))) ≫ f (ε k) =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
          rw [← Category.assoc a, ← Category.assoc b, hab])
        ((X (ε k)).map a.op ((X (ε k)).map (mk k).op (y.2.1 k).1))
        (descentOver_map a _ (hrk k)) :=
  descentTransportElem_comp (hφ_snd := hφ_snd) (hφ_comp := hφ_comp) _ _ _ _

include hφ_snd hφ_nat hφ_comp hφ_id in
/-- Part of the tail steps in `glueMap_isPullback_exists_key_transport`, split
out so each declaration stays under the heartbeat limit. -/
private theorem glueMap_isPullback_exists_key_transport_tail {W : Schemeᵒᵖ} {i : ι}
    (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    (hmk_fst : ∀ k : K, mk k ≫ pullback.fst y.1 (f (ε k)) =
      pullback.fst (w ≫ f i) (f (ε k))) (hy1 : y.1 = w ≫ f i)
    {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
    (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (hab : a ≫ pullback.fst (w ≫ f i) (f (ε k)) = b ≫ pullback.fst (w ≫ f i) (f (ε l)))
    (θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)))
    (hθ_fst : θ ≫ pullback.fst (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      a ≫ mk k)
    (hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)))
    (hθlift : θ ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst y.1 (f (ε k)))
          (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition]) =
        b ≫ mk l) :

    descentTransportElem (φ := φ)
          (w := show (a ≫ pullback.snd (w ≫ f i) (f (ε k))) ≫ f (ε k) =
              (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
            rw [Category.assoc a (pullback.snd (w ≫ f i) (f (ε k))) (f (ε k)), ← pullback.condition, ← Category.assoc a (pullback.fst (w ≫ f i) (f (ε k))) (w ≫ f i), hab, Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i), pullback.condition, hθ_snd, ← Category.assoc b (mk l) (pullback.snd y.1 (f (ε l))), Category.assoc (b ≫ mk l) (pullback.snd y.1 (f (ε l))) (f (ε l)), ← pullback.condition (f := y.1) (g := f (ε l)), ← Category.assoc (b ≫ mk l) (pullback.fst y.1 (f (ε l))) y.1, Category.assoc b (mk l) (pullback.fst y.1 (f (ε l))), hmk_fst, hy1, ← pullback.condition (f := w ≫ f i) (g := f (ε l)), ← Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i)])
          ((X (ε k)).map a.op ((X (ε k)).map (mk k).op (y.2.1 k).1)) (descentOver_map a _ (hrk k))
      = descentTransportElem (φ := φ)
          (w := show (θ ≫ (pullback.fst _ _ ≫ pullback.snd y.1 (f (ε k)))) ≫ f (ε k) =
              (θ ≫ pullback.snd _ _) ≫ f (ε l) from ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) (Category.assoc _ _ _)).trans ((congrArg (θ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))))

          ((X (ε k)).map θ.op ((X (ε k)).map (pullback.fst _ _).op (y.2.1 k).1))
          (descentOver_map θ _ (descentOver_map _ _ (y.2.1 k).2)) := by
  exact descentTransportElem_map_trans (hφ_snd := hφ_snd)
      (w₁ := show (a ≫ pullback.snd (w ≫ f i) (f (ε k))) ≫ f (ε k) =
          (θ ≫ pullback.snd _ _) ≫ f (ε l) from by rw [Category.assoc a (pullback.snd (w ≫ f i) (f (ε k))) (f (ε k)), ← pullback.condition, ← Category.assoc a (pullback.fst (w ≫ f i) (f (ε k))) (w ≫ f i), hab, Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i), pullback.condition, hθ_snd, ← Category.assoc b (mk l) (pullback.snd y.1 (f (ε l))), Category.assoc (b ≫ mk l) (pullback.snd y.1 (f (ε l))) (f (ε l)), ← pullback.condition (f := y.1) (g := f (ε l)), ← Category.assoc (b ≫ mk l) (pullback.fst y.1 (f (ε l))) y.1, Category.assoc b (mk l) (pullback.fst y.1 (f (ε l))), hmk_fst, hy1, ← pullback.condition (f := w ≫ f i) (g := f (ε l)), ← Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i)])
      (w₂ := show (θ ≫ (pullback.fst _ _ ≫ pullback.snd y.1 (f (ε k)))) ≫ f (ε k) =
          (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
        rw [← Category.assoc θ, hθ_fst, Category.assoc a, hmk_snd, Category.assoc a (pullback.snd (w ≫ f i) (f (ε k))) (f (ε k)), ← pullback.condition, ← Category.assoc a (pullback.fst (w ≫ f i) (f (ε k))) (w ≫ f i), hab, Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i), pullback.condition, hθ_snd, ← Category.assoc b (mk l) (pullback.snd y.1 (f (ε l))), Category.assoc (b ≫ mk l) (pullback.snd y.1 (f (ε l))) (f (ε l)), ← pullback.condition (f := y.1) (g := f (ε l)), ← Category.assoc (b ≫ mk l) (pullback.fst y.1 (f (ε l))) y.1, Category.assoc b (mk l) (pullback.fst y.1 (f (ε l))), hmk_fst, hy1, ← pullback.condition (f := w ≫ f i) (g := f (ε l)), ← Category.assoc b (pullback.fst (w ≫ f i) (f (ε l))) (w ≫ f i)])
      a (mk k) θ (pullback.fst _ _) hθ_fst
      (by rw [← hmk_snd, ← Category.assoc, ← hθ_fst, Category.assoc])
      (hrk k) ((y.2).1 k).2



include hφ_snd hφ_nat hφ_comp hφ_id in
/-- Part of the tail steps in `glueMap_isPullback_exists_key_transport`, split
out so each declaration stays under the heartbeat limit. -/
private theorem glueMap_isPullback_exists_key_transport_tail2 {W : Schemeᵒᵖ} {i : ι}
    (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    (hmk_fst : ∀ k : K, mk k ≫ pullback.fst y.1 (f (ε k)) =
      pullback.fst (w ≫ f i) (f (ε k))) (hy1 : y.1 = w ≫ f i)
    {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
    (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (hab : a ≫ pullback.fst (w ≫ f i) (f (ε k)) = b ≫ pullback.fst (w ≫ f i) (f (ε l)))
    (θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)))
    (hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)))
    (hθlift : θ ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst y.1 (f (ε k)))
          (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition]) =
        b ≫ mk l) :
    (X (ε l)).map θ.op (descentTransportElem (φ := φ)
      (w := show ((pullback.fst _ _ ≫ pullback.snd y.1 (f (ε k))) ≫ f (ε k)) =
          pullback.snd _ _ ≫ f (ε l) from
        (Category.assoc _ _ _).trans pullback.condition)
      ((X (ε k)).map (pullback.fst _ _).op (y.2.1 k).1)
      (descentOver_map _ _ (y.2.1 k).2))
      = (X (ε l)).map (b ≫ mk l).op (y.2.1 l).1 := by
  exact (congrArg (fun t => (X (ε l)).map θ.op t)
    ((descentTransportElem_congr₂ rfl rfl rfl _ _ _ _).trans ((y.2).2 k l))).trans
    (by rw [← Functor.map_comp_apply, ← op_comp];
        exact congrArg (fun t => (X (ε l)).map t.op ((y.2).1 l).1) hθlift)


include hφ_snd hφ_nat hφ_comp hφ_id in
/-- The transport equality in `glueMap_isPullback_exists_key` (the `hT` step),
split out with abstract arguments so each declaration stays under the
heartbeat limit. -/
private theorem glueMap_isPullback_exists_key_transport {W : Schemeᵒᵖ} {i : ι}
    (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    (hmk_fst : ∀ k : K, mk k ≫ pullback.fst y.1 (f (ε k)) =
      pullback.fst (w ≫ f i) (f (ε k))) (hy1 : y.1 = w ≫ f i)
    {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
    (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (hab : a ≫ pullback.fst (w ≫ f i) (f (ε k)) = b ≫ pullback.fst (w ≫ f i) (f (ε l)))
    (θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)))
    (hθ_fst : θ ≫ pullback.fst (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      a ≫ mk k)
      (hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)) )
    (hθlift : θ ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst y.1 (f (ε k)))
          (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition]) =
        b ≫ mk l)
    :
    descentTransportElem (φ := φ)
        (w := show (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition]
          rw [← Category.assoc a, ← Category.assoc b, hab])
        ((X i).map a.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k))) (descentOver_map a _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk k)))) =
      descentTransportElem (φ := φ)
        (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])

        ((X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
          (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l))) (descentOver_map b _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l)))) := by
  have hRHS := glueMap_isPullback_exists_key_transport_rhs (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
    (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y mk hmk_snd hrk b θ hθ_snd
  rw [hRHS]
  calc descentTransportElem (φ := φ)
        (w := show (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i =
            (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
          simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
          rw [← Category.assoc a, ← Category.assoc b, hab])
        ((X i).map a.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
        (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
      pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k))) (descentOver_map a _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk k))))
      = descentTransportElem (φ := φ)
          (w := show (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i =
              (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
            rw [← Category.assoc a, ← Category.assoc b, hab])
          (descentTransportElem (φ := φ)
            (w := show (a ≫ pullback.snd (w ≫ f i) (f (ε k))) ≫ f (ε k) =
                (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i from by
              simp only [Category.assoc, ← pullback.condition])
            ((X (ε k)).map a.op ((X (ε k)).map (mk k).op (y.2.1 k).1)) (descentOver_map a _ (hrk k)))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _
            (descentOver_map a _ (hrk k))) := by
        congr 1
        exact (descentTransportElem_nat (hφ_nat := hφ_nat) a _ _ _ _).symm
    _ = (X (ε l)).map (b ≫ mk l).op (y.2.1 l).1 :=
        (glueMap_isPullback_exists_key_transport_comp (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
          (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y mk hmk_snd hrk a b θ hθ_snd hab).trans
        ((glueMap_isPullback_exists_key_transport_tail (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
          (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y mk hmk_snd hrk hmk_fst hy1 a b hab θ hθ_fst hθ_snd hθlift).trans
        ((descentTransportElem_nat (hφ_nat := hφ_nat) θ _ _ _ _).trans
        (glueMap_isPullback_exists_key_transport_tail2 (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
          (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y mk hmk_snd hrk hmk_fst hy1 a b hab θ hθ_snd hθlift)))


include hφ_snd hφ_nat hφ_comp hφ_id in
/-- Compatibility of the transported family in `glueMap_isPullback_exists` (the
`hKEY` step), split out with abstract `mk`/`hrk` arguments so each declaration
stays under the heartbeat limit. -/
private theorem glueMap_isPullback_exists_key {W : Schemeᵒᵖ} {i : ι} (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (hy1 : y.1 = w ≫ f i)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_fst : ∀ k : K, mk k ≫ pullback.fst y.1 (f (ε k)) =
      pullback.fst (w ≫ f i) (f (ε k)))
    (hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
    (b : Z ⟶ pullback (w ≫ f i) (f (ε l)))
    (hab : a ≫ pullback.fst (w ≫ f i) (f (ε k)) = b ≫ pullback.fst (w ≫ f i) (f (ε l))) :
    (X i).map a.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k)) =
      (X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
          (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l)) := by
  set θ : Z ⟶ pullback (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) :=
    pullback.lift (a ≫ mk k) (b ≫ mk l ≫ pullback.snd y.1 (f (ε l))) (by
      calc (a ≫ mk k) ≫ (pullback.snd y.1 (f (ε k)) ≫ f (ε k))
          = a ≫ pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k) := by
            rw [← Category.assoc (a ≫ mk k) (pullback.snd y.1 (f (ε k))) (f (ε k)),
              Category.assoc a (mk k) (pullback.snd y.1 (f (ε k))), hmk_snd,
              Category.assoc]
        _ = a ≫ pullback.fst (w ≫ f i) (f (ε k)) ≫ (w ≫ f i) := by
            simp only [Category.assoc, ← pullback.condition]
        _ = b ≫ pullback.fst (w ≫ f i) (f (ε l)) ≫ (w ≫ f i) := by
            simp only [← Category.assoc, hab]
        _ = (b ≫ mk l ≫ pullback.snd y.1 (f (ε l))) ≫ f (ε l) := by
            simp only [Category.assoc, hmk_snd, ← pullback.condition]) with hθdef
  have hθ_fst : θ ≫ pullback.fst (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      a ≫ mk k := pullback.lift_fst _ _ _
  have hθ_snd : θ ≫ pullback.snd (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) (f (ε l)) =
      b ≫ mk l ≫ pullback.snd y.1 (f (ε l)) := pullback.lift_snd _ _ _
  have hθlift : θ ≫ pullback.lift (pullback.fst _ _ ≫ pullback.fst y.1 (f (ε k)))
        (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition]) =
      b ≫ mk l := by
    apply pullback.hom_ext
    · rw [Category.assoc θ, pullback.lift_fst, ← Category.assoc θ, hθ_fst,
        Category.assoc a, hmk_fst, Category.assoc b, hmk_fst]
      exact hab
    · rw [Category.assoc θ, pullback.lift_snd, hθ_snd, Category.assoc b, hmk_snd]
  have hT := glueMap_isPullback_exists_key_transport (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
    (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y mk hmk_snd hrk hmk_fst hy1 a b hab θ hθ_fst hθ_snd hθlift
  calc (X i).map a.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k))
      = descentTransportElem (φ := φ)
          (w := show ((θ ≫ pullback.snd _ _) ≫ f (ε l)) =
              (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
            rw [← Category.assoc b, ← Category.assoc a, ← hab])
          (descentTransportElem (φ := φ)
            (w := show (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i =
                (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
              simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
              rw [← Category.assoc a, ← Category.assoc b, hab])
            ((X i).map a.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k))) (descentOver_map a _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk k)))))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map a _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk k))))) :=
        (descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
          (hφ_id := hφ_id) _ _ _ _).symm
    _ = descentTransportElem (φ := φ)
          (w := show ((θ ≫ pullback.snd _ _) ≫ f (ε l)) =
              (a ≫ (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) ≫ f i from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab]
            rw [← Category.assoc b, ← Category.assoc a, ← hab])
          (descentTransportElem (φ := φ)
            (w := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
                (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
              simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])

            ((X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
          (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l))) (descentOver_map b _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l)))))
          (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map b _ ((descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l))))) :=
        descentTransportElem_congr₂ rfl rfl hT _ _ _ _
    _ = (X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
          (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l)) := by
        have h := descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp) (hφ_id := hφ_id)
          (w₁ := show (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i =
              (θ ≫ pullback.snd _ _) ≫ f (ε l) from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition])
          (w₂ := show ((θ ≫ pullback.snd _ _) ≫ f (ε l)) =
              (b ≫ (pullback.fst (w ≫ f i) (f (ε l)) ≫ w)) ≫ f i from by
            simp only [Category.assoc, hθ_snd, hmk_snd, ← pullback.condition, hab])
          (x := ((X i).map b.op (descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε l)) ≫ f (ε l)) =
          (pullback.fst (w ≫ f i) (f (ε l)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε l)).map (mk l).op (y.2.1 l).1) (hrk l))))
          (hx := descentOver_map b _ (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk l)))
        convert h using 2
        rw [← Category.assoc a, ← Category.assoc b, hab]

include hφ_snd hφ_nat hφ_comp hφ_id in
/-- The glued element maps to `y` in `glueMap_isPullback_exists` (the `ha`
step), split out with abstract arguments so each declaration stays under the
heartbeat limit. -/
private theorem glueMap_isPullback_exists_glue {W : Schemeᵒᵖ} {i : ι} (w : W.unop ⟶ U i)
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W) (hy1 : y.1 = w ≫ f i)
    (mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)))
    (hmk_lift : ∀ k : K, mk k =
      pullback.lift (pullback.fst (w ≫ f i) (f (ε k))) (pullback.snd (w ≫ f i) (f (ε k)))
        (by rw [← hy1]; exact pullback.condition))
    (hrk : ∀ k : K, (π (ε k)).app _ ((X (ε k)).map (mk k).op (y.2.1 k).1) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))))
    (x : (X i).obj W)
    (hxk : ∀ k : K, (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x =
      descentTransportElem (φ := φ) (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm) ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k))
    (hπx : (π i).app W x = w) :
    (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x = y := by
  have hfst : (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x).1 = y.1 := by
    have h1 : (glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
          (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x).1 =
        ((π i).app W x) ≫ f i := rfl
    rw [h1, hπx]
    exact hy1.symm
  have ha : (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x = y := by
    refine Sigma.ext_iff.mpr ⟨hfst, ?_⟩
    refine (Subtype.heq_iff_coe_heq (congrArg (fun q => ∀ k : K,
        {x_1 : (X (ε k)).obj (op (pullback q (f (ε k)))) //
          (π (ε k)).app _ x_1 = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) hfst) ?_).mpr ?_
    · exact congr_arg_heq (fun q => fun s : ∀ k : K,
        {x_1 : (X (ε k)).obj (op (pullback q (f (ε k)))) //
          (π (ε k)).app _ x_1 = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))} =>
        ∀ k l : K, descentTransportElem (f := f) (X := X) (π := π) (φ := φ)
          (w := show (pullback.fst _ _ ≫ pullback.snd q (f (ε k))) ≫ f (ε k) =
              pullback.snd _ _ ≫ f (ε l) from by
            rw [Category.assoc]; exact pullback.condition)
          ((X (ε k)).map (pullback.fst _ _).op (s k).1)
          (descentOver_map (pullback.fst _ _) _ (s k).2) =
        (X (ε l)).map (pullback.lift (pullback.fst _ _ ≫ pullback.fst q (f (ε k)))
          (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition])).op (s l).1) hfst
    · refine (Equiv.cast_eq_iff_heq (congrArg (fun q => ∀ k : K,
          {x_1 : (X (ε k)).obj (op (pullback q (f (ε k)))) //
            (π (ε k)).app _ x_1 = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) hfst)).mp ?_
      funext k
      apply Subtype.ext
      simp only [Equiv.cast_apply]
      refine (cast_cech_apply hfst _ k).trans ?_
      have h1 : (((glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x).2.1 k).1 =
          descentTransportElem (φ := φ)
            (w := show ((pullback.fst ((π i).app W x ≫ f i) (f (ε k)) ≫ w) ≫ f i) =
                pullback.snd ((π i).app W x ≫ f i) (f (ε k)) ≫ f (ε k) from by
              rw [← hπx]; exact (Category.assoc _ _ _).trans pullback.condition)
            ((X i).map (pullback.fst ((π i).app W x ≫ f i) (f (ε k))).op x)
            (descentOver_map _ _ (show (π i).app W x = yonedaEquiv (yoneda.map w) from by
              rw [hπx]; exact (yonedaEquiv_yoneda_map w).symm)) := by
        show ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
            (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i W x).2.1 k).1 = _
        simp only [glueMapApp]
        exact descentTransportElem_congr₂
          (congrArg (fun t => pullback.fst ((π i).app W x ≫ f i) (f (ε k)) ≫ t) hπx)
          rfl rfl _ _ _ _
      rw [h1]
      have hback : descentTransportElem (φ := φ)
            (w := show (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) =
                (pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i from
              pullback.condition.symm.trans
                ((congrArg _ hy1).trans (Category.assoc _ _ _).symm))
            ((y.2).1 k).1 ((y.2).1 k).2 =
          (X i).map (pullback.fst y.1 (f (ε k))).op x := by
        calc descentTransportElem (φ := φ)
              (w := show (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) =
                  (pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i from
                pullback.condition.symm.trans
                  ((congrArg _ hy1).trans (Category.assoc _ _ _).symm))
              ((y.2).1 k).1 ((y.2).1 k).2
            = descentTransportElem (φ := φ)
                (w := show (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) =
                    (pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i from
                  pullback.condition.symm.trans
                    ((congrArg _ hy1).trans (Category.assoc _ _ _).symm))
                (cast (congrArg (fun q => (X (ε k)).obj (op (pullback q (f (ε k)))))
                  hy1.symm) ((X (ε k)).map (mk k).op (y.2.1 k).1)) _ := by
              congr 1
              rw [hmk_lift k]
              exact (cast_map_pullback_lift hy1.symm ((y.2).1 k).1).symm
          _ = cast (congrArg (fun q => (X i).obj (op (pullback q (f (ε k))))) hy1.symm)
                (descentTransportElem (φ := φ)
                  (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
                      (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
                    pullback.condition.symm.trans (Category.assoc _ _ _).symm)
                  ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k)) :=
              (cast_descentTransportElem' w rfl hy1.symm ((X (ε k)).map (mk k).op (y.2.1 k).1) (hrk k)).symm
          _ = cast (congrArg (fun q => (X i).obj (op (pullback q (f (ε k))))) hy1.symm)
                ((X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x) := by
              congr 1
              exact (hxk k).symm
          _ = (X i).map (pullback.fst y.1 (f (ε k))).op x :=
              cast_map_pullback_fst₂ hy1.symm x
      refine (cast_descentTransportElem w (by
        show w ≫ f i = ((π i).app W x) ≫ f i
        rw [hπx]) hfst _ _).trans ?_
      refine (descentTransportElem_congr₂ (y₂ := (X i).map (pullback.fst y.1 (f (ε k))).op x) rfl rfl ?_ ?_ ?_ ?_ ?_).trans ?_
      · exact cast_map_pullback_fst₂ hfst x
      · exact descentOver_map _ _ (show (π i).app W x = yonedaEquiv (yoneda.map w) from by
          rw [hπx]; exact (yonedaEquiv_yoneda_map w).symm)
      · exact (Category.assoc _ _ _).trans ((congrArg _ hy1.symm).trans pullback.condition)
      calc descentTransportElem (φ := φ)
            (w := show ((pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i) =
                pullback.snd y.1 (f (ε k)) ≫ f (ε k) from
              (Category.assoc _ _ _).trans ((congrArg _ hy1.symm).trans pullback.condition))
            ((X i).map (pullback.fst y.1 (f (ε k))).op x)
            (descentOver_map _ _ (show (π i).app W x = yonedaEquiv (yoneda.map w) from by
              rw [hπx]; exact (yonedaEquiv_yoneda_map w).symm))
          = descentTransportElem (φ := φ)
              (w := show ((pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i) =
                  pullback.snd y.1 (f (ε k)) ≫ f (ε k) from
                (Category.assoc _ _ _).trans ((congrArg _ hy1.symm).trans pullback.condition))
              (descentTransportElem (φ := φ)
                (w := show (pullback.snd y.1 (f (ε k)) ≫ f (ε k)) =
                    (pullback.fst y.1 (f (ε k)) ≫ w) ≫ f i from
                  pullback.condition.symm.trans
                    ((congrArg _ hy1).trans (Category.assoc _ _ _).symm))
                ((y.2).1 k).1 ((y.2).1 k).2)
              (descentTransportElem_over (hφ_snd := hφ_snd) _ _ ((y.2).1 k).2) :=
            descentTransportElem_congr₂ rfl rfl hback.symm _ _ _ _
        _ = ((y.2).1 k).1 :=
            descentTransportElem_involutive (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
              (hφ_id := hφ_id) _ _ _ _
  exact ha

include hφ_snd hφ_nat hφ_comp hφ_id in
/-- Existence in `glueMap_isPullback`: given `(q, s)` in the glued presheaf over `W` and
`u` over `U i` with `u ≫ f i = q`, the transports of the components of `s` glue to an element
of `X i (W)` along the pulled-back small subfamily covering, by the sheaf property of `X i`.
-/
private theorem glueMap_isPullback_exists
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i))
    (hK : Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k)) ∈ Scheme.fppfTopology T)
    (i : ι) {W : Schemeᵒᵖ}
    (y : (Over.sigmaPresheaf (cechPresheaf (f := f) (X := X) (π := π) (φ := φ)
      (hφ_nat := hφ_nat) (K := K) (ε := ε))).obj W)
    (u : (yoneda.obj (U i)).obj W)
    (h : (glueProj (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε)).app W y = (yoneda.map (f i)).app W u) :
    ∃ x : (X i).obj W, (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x = y ∧ (π i).app W x = u := by
  have hSgen : ∀ w : W.unop ⟶ U i,
      Sieve.ofArrows (fun k => pullback (w ≫ f i) (f (ε k)))
          (fun k => pullback.fst (w ≫ f i) (f (ε k))) ∈ Scheme.fppfTopology W.unop := by
    intro w
    rw [Sieve.ofArrows_eq_pullback_of_isPullback _ (fun k => IsPullback.of_hasPullback _ _)]
    exact GrothendieckTopology.pullback_stable Scheme.fppfTopology (w ≫ f i) hK
  set w : W.unop ⟶ U i := u with hwdef
  have hS := hSgen w
  have hu : u = yonedaEquiv (yoneda.map w) := by
    rw [yonedaEquiv_yoneda_map, hwdef]
  have hy1 : y.1 = w ≫ f i := by
    have h2 : yonedaEquiv (yoneda.map y.1) = yonedaEquiv (yoneda.map (w ≫ f i)) := by
      have hh : yonedaEquiv (yoneda.map y.1) = (yoneda.map (f i)).app W u := h
      rw [hu, ← yonedaEquiv_comp, ← yoneda.map_comp] at hh
      exact hh
    calc y.1 = yonedaEquiv (yoneda.map y.1) := (yonedaEquiv_yoneda_map _).symm
      _ = yonedaEquiv (yoneda.map (w ≫ f i)) := h2
      _ = w ≫ f i := yonedaEquiv_yoneda_map _
  set mk : ∀ k : K, pullback (w ≫ f i) (f (ε k)) ⟶ pullback y.1 (f (ε k)) :=
    fun k => pullback.lift (pullback.fst (w ≫ f i) (f (ε k)))
      (pullback.snd (w ≫ f i) (f (ε k)))
      (by rw [hy1]; exact pullback.condition) with hmkdef
  set rk : ∀ k : K, (X (ε k)).obj (op (pullback (w ≫ f i) (f (ε k)))) :=
    fun k => (X (ε k)).map (mk k).op (y.2.1 k).1 with hrkdef
  have hrk : ∀ k : K, (π (ε k)).app _ (rk k) =
      yonedaEquiv (yoneda.map (pullback.snd (w ≫ f i) (f (ε k)))) := fun k =>
    (descentOver_map (mk k) _ (y.2.1 k).2).trans
      (congrArg yonedaEquiv (congrArg yoneda.map (pullback.lift_snd _ _ _)))
  have hmk_fst : ∀ k : K, mk k ≫ pullback.fst y.1 (f (ε k)) =
      pullback.fst (w ≫ f i) (f (ε k)) := fun k => pullback.lift_fst _ _ _
  have hmk_snd : ∀ k : K, mk k ≫ pullback.snd y.1 (f (ε k)) =
      pullback.snd (w ≫ f i) (f (ε k)) := fun k => pullback.lift_snd _ _ _
  set tk : ∀ k : K, (X i).obj (op (pullback (w ≫ f i) (f (ε k)))) :=
    fun k => descentTransportElem (φ := φ)
      (w := show (pullback.snd (w ≫ f i) (f (ε k)) ≫ f (ε k)) =
          (pullback.fst (w ≫ f i) (f (ε k)) ≫ w) ≫ f i from
        pullback.condition.symm.trans (Category.assoc _ _ _).symm)
      (rk k) (hrk k) with htkdef
  have htk_over : ∀ k : K, (π i).app _ (tk k) =
      yonedaEquiv (yoneda.map (pullback.fst (w ≫ f i) (f (ε k)) ≫ w)) := fun k =>
    descentTransportElem_over (hφ_snd := hφ_snd) _ _ (hrk k)
  have hKEY : ∀ {Z : Scheme.{u}} {k l : K} (a : Z ⟶ pullback (w ≫ f i) (f (ε k)))
      (b : Z ⟶ pullback (w ≫ f i) (f (ε l))),
      a ≫ pullback.fst (w ≫ f i) (f (ε k)) = b ≫ pullback.fst (w ≫ f i) (f (ε l)) →
      (X i).map a.op (tk k) = (X i).map b.op (tk l) :=
    glueMap_isPullback_exists_key (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y hy1 mk hmk_fst hmk_snd hrk
  have hcompat : Presieve.Arrows.Compatible (X i)
      (fun k => pullback.fst (w ≫ f i) (f (ε k))) tk :=
    fun k l Z a b hab => hKEY a b hab
  set fam0 := hcompat.familyOfElements with hfam0def
  have hcompat0 : fam0.Compatible := hcompat.familyOfElements_compatible
  have hSheaf := (hX i) _ hS
  set x := hSheaf.amalgamate fam0.sieveExtend hcompat0.sieveExtend with hxdef
  have hxk : ∀ k : K, (X i).map (pullback.fst (w ≫ f i) (f (ε k))).op x = tk k := by
    intro k
    exact (hSheaf.valid_glue hcompat0.sieveExtend _ _).trans
      ((Presieve.extend_agrees hcompat0 (Presieve.ofArrows.mk k)).trans
        (hcompat.familyOfElements_ofArrows_mk k))
  have hπx : (π i).app W x = u := by
    have hSheafY := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj (U i))) _ hS
    apply hSheafY.isSeparatedFor.ext
    intro Y g hg
    obtain ⟨k, α, rfl⟩ := ((Sieve.mem_ofArrows_iff
      (fun k => pullback (w ≫ f i) (f (ε k))) (fun k => pullback.fst (w ≫ f i) (f (ε k))) g).mp hg)
    rw [← NatTrans.naturality_apply (π i) (α ≫ pullback.fst (w ≫ f i) (f (ε k))).op x]
    simp only [op_comp, Functor.map_comp_apply, hxk k]
    rw [NatTrans.naturality_apply, htk_over k, hu,
      yonedaEquiv_naturality', yonedaEquiv_naturality', ← yoneda.map_comp, ← yoneda.map_comp,
      yonedaEquiv_naturality', ← yoneda.map_comp]
    rfl
  have ha : (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W x = y :=
    glueMap_isPullback_exists_glue (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) (hφ_id := hφ_id) w y hy1 mk (fun k => rfl) hrk x (fun k => hxk k)
      (hπx.trans hwdef.symm)
  exact ⟨x, ha, hπx⟩

include hφ_snd hφ_nat hφ_comp in
/-- Commutativity of the glueing square, split out of `glueMap_isPullback` so the
final assembly stays under the heartbeat limit without raising it. -/
private theorem glueMap_glueProj_comm (i : ι) :
    glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
        (hφ_comp := hφ_comp) (K := K) (ε := ε) i ≫
      glueProj (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K) (ε := ε) =
      π i ≫ yoneda.map (f i) := by
  ext W x
  show yonedaEquiv (yoneda.map ((glueMapApp (f := f) (X := X) (π := π) (φ := φ)
      (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε)
      i W x).1)) =
    (yoneda.map (f i)).app W ((π i).app W x)
  simp only [glueMapApp, yonedaEquiv_yoneda_map]
  rfl

include hφ_snd hφ_nat hφ_comp in
/-- Commutativity of the glueing square at each object, from
`glueMap_glueProj_comm`. -/
private theorem glueMap_glueProj_app_comm (i : ι) (W : Schemeᵒᵖ) :
    ((glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
        (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W) ≫
      ((glueProj (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K)
        (ε := ε)).app W) =
    ((π i).app W) ≫ ((yoneda.map (f i)).app W) :=
  NatTrans.congr_app (glueMap_glueProj_comm (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
    (hφ_comp := hφ_comp) i) W

/-- Abstract elementwise criterion for a pullback square in `Type`: the
commutativity, injectivity on elements, and existence on elements, via
`Types.isPullback_iff`. Stated abstractly so applying it to the glueing square
does not unfold the glued presheaf. -/
private theorem isPullback_of_types_conditions {A B C D : Type u}
    {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (hw : t ≫ r = l ≫ b)
    (hinj : ∀ x₁ x₂ : A, t x₁ = t x₂ → l x₁ = l x₂ → x₁ = x₂)
    (hsurj : ∀ (y : B) (u : C), r y = b u → ∃ x : A, t x = y ∧ l x = u) :
    IsPullback t l r b := by
  rw [Types.isPullback_iff]
  exact ⟨hw, fun x₁ x₂ h => hinj x₁ x₂ h.1 h.2, hsurj⟩

include hφ_snd hφ_nat hφ_comp hφ_id in
/-- The glueing square at each object `W`, split out of `glueMap_isPullback`:
uniqueness is `glueMap_isPullback_unique`, existence is
`glueMap_isPullback_exists`, commutativity is `glueMap_glueProj_comm`. -/
private theorem glueMap_isPullback_app
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i))
    (hK : Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k)) ∈ Scheme.fppfTopology T)
    (i : ι) (W : Schemeᵒᵖ) :
    IsPullback ((glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i).app W) ((π i).app W)
      ((glueProj (f := f) (X := X) (π := π) (φ := φ) (hφ_nat := hφ_nat) (K := K)
        (ε := ε)).app W) ((yoneda.map (f i)).app W) :=
  isPullback_of_types_conditions
    (glueMap_glueProj_app_comm (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) i W)
    (fun x₁ x₂ ht hl => glueMap_isPullback_unique (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) (hφ_id := hφ_id) hX hK i ht hl)
    (fun y u h => glueMap_isPullback_exists (hφ_snd := hφ_snd) (hφ_nat := hφ_nat)
      (hφ_comp := hφ_comp) (hφ_id := hφ_id) hX hK i y u h)

include hφ_id in
/-- Assume every `X i` is an fppf sheaf and the selected small subfamily
`Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k))` covers `T` in the fppf topology
(the descent datum `φ` is coherent: `hφ_snd`, `hφ_nat`, `hφ_comp`, `hφ_id`). Then each
square `(a i, π i, p, yoneda.map (f i))` in the category of presheaves on schemes, with
top-left vertex `X i`, glued presheaf `Y = Over.sigmaPresheaf (cechPresheaf ...)`,
`yoneda.obj (U i)` and `yoneda.obj T`, is cartesian. On elements, given
`(q, s) ∈ Y (W)` and `w : W ⟶ U i` with `w ≫ f i = q`, the transports of the components
`s k` glue to a unique element of `X i (W)` along the covering obtained by pulling back
the small subfamily covering of step 1 along `w`, by the sheaf property `hX i`. -/
@[blueprint "fppf_presheaf_descent_glue_isPullback"]
theorem glueMap_isPullback
    (hX : ∀ i, Presieve.IsSheaf Scheme.fppfTopology (X i))
    (hK : Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k)) ∈ Scheme.fppfTopology T)
    (i : ι) :
    IsPullback (glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i) (π i)
      glueProj (yoneda.map (f i)) :=
  IsPullback.of_forall_isPullback_app fun W => glueMap_isPullback_app
    (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (hφ_id := hφ_id) hX hK i W

/-- Compatibility of the glueing maps with `φ`: for a common test scheme `V`, indices
`i k`, maps `g : V ⟶ U i`, `h : V ⟶ U k` and `w : g ≫ f i = h ≫ f k`, one has
`φ V i k g h w ≫ pullback.fst _ _ ≫ glueMap k = pullback.fst _ _ ≫ glueMap i` as morphisms
`pullback (π i) (yoneda.map g) ⟶ Y`, where the glueing maps are formed from `φ` satisfying
`hφ_snd`, `hφ_nat`, `hφ_comp` and the subfamily `ε : K → ι`. On elements via `yoneda` this
is the cocycle for transport (`descentTransportElem_comp`). -/
@[blueprint "fppf_presheaf_descent_glue_compat"]
theorem glueMap_compat (V : Scheme.{u}) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
    (w : g ≫ f i = h ≫ f k) :
    φ V i k g h w ≫ pullback.fst _ _ ≫
        glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k =
      pullback.fst _ _ ≫ glueMap (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i := by
  apply hom_ext_yoneda
  intro W η
  set t := yonedaEquiv (η ≫ pullback.snd _ _) with ht
  set x : (X i).obj (op W) := yonedaEquiv (η ≫ pullback.fst _ _) with hxdef
  have hxover : (π i).app (op W) x = yonedaEquiv (yoneda.map (t ≫ g)) := by
    rw [hxdef, ← yonedaEquiv_comp, Category.assoc, pullback.condition]
    simp [ht, yoneda.map_comp]
    exact congrArg (· ≫ yoneda.map g) (Equiv.symm_apply_apply yonedaEquiv (η ≫ pullback.snd _ _)).symm
  set L : yoneda.obj W ⟶ pullback (π i) (yoneda.map (t ≫ g)) :=
    pullback.lift (yonedaEquiv.symm x) (𝟙 (yoneda.obj W))
      (by rw [yonedaEquiv_symm_naturality_right, hxover]; simp) with hL
  have hη : η = L ≫ pullback.map (π i) (yoneda.map (t ≫ g)) (π i) (yoneda.map g)
      (𝟙 (X i)) (yoneda.map t) (𝟙 (yoneda.obj (U i))) (by simp) (by simp) := by
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      simp [hL, hxdef, pullback.map, pullback.lift_fst]
    · apply yonedaEquiv.injective
      simp [hL, ← ht, pullback.map, pullback.lift_snd]
      rw [yonedaEquiv_yoneda_map]
  have htransport : yonedaEquiv (η ≫ φ V i k g h w ≫ pullback.fst _ _) =
      descentTransportElem (φ := φ)
        (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
          rw [Category.assoc, Category.assoc, w]) x hxover := by
    rw [descentTransportElem_eq]
    congr 1
    rw [hη]
    calc L ≫ pullback.map (π i) (yoneda.map (t ≫ g)) (π i) (yoneda.map g)
            (𝟙 (X i)) (yoneda.map t) (𝟙 (yoneda.obj (U i))) (by simp) (by simp) ≫
          φ V i k g h w ≫ pullback.fst _ _
        = L ≫ (pullback.map (π i) (yoneda.map (t ≫ g)) (π i) (yoneda.map g)
            (𝟙 (X i)) (yoneda.map t) (𝟙 (yoneda.obj (U i))) (by simp) (by simp) ≫
          φ V i k g h w) ≫ pullback.fst _ _ := by simp only [Category.assoc]
      _ = L ≫ (φ W i k (t ≫ g) (t ≫ h) (by rw [Category.assoc, Category.assoc, w]) ≫
            pullback.map (π k) (yoneda.map (t ≫ h)) (π k) (yoneda.map h)
            (𝟙 (X k)) (yoneda.map t) (𝟙 (yoneda.obj (U k))) (by simp) (by simp)) ≫
          pullback.fst _ _ :=
        congrArg (fun u => L ≫ u ≫ pullback.fst _ _) (hφ_nat V W t i k g h w).symm
      _ = L ≫ φ W i k (t ≫ g) (t ≫ h) (by rw [Category.assoc, Category.assoc, w]) ≫
          pullback.fst _ _ := by
        simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.id_comp,
          Category.comp_id]
  apply yonedaEquiv.injective
  simp only [Category.assoc, yonedaEquiv_comp]
  show glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k _
        (yonedaEquiv (η ≫ φ V i k g h w ≫ pullback.fst _ _)) =
      glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd)
        (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) i _
        (yonedaEquiv (η ≫ pullback.fst _ _))
  rw [htransport]
  have hπt : (π k).app (op W) (descentTransportElem (φ := φ)
        (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
          rw [Category.assoc, Category.assoc, w]) x hxover) = t ≫ h := by
    rw [descentTransportElem_over (hφ_snd := hφ_snd) _ _ hxover, yonedaEquiv_yoneda_map]
  have hπx : (π i).app (op W) x = t ≫ g := by
    rw [hxover, yonedaEquiv_yoneda_map]
  have hfstEq : (π k).app (op W) (descentTransportElem (φ := φ)
        (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
          rw [Category.assoc, Category.assoc, w]) x hxover) ≫ f k =
      (π i).app (op W) x ≫ f i := by
    rw [hπt, hπx]
    simp only [Category.assoc, ← w]
  have hcast : ∀ l : K, cast (congrArg (fun q => (X (ε l)).obj
        (op (pullback q (f (ε l))))) hfstEq)
      (descentTransportElem (φ := φ)
        (w := show ((pullback.fst _ _ ≫ (π k).app (op W)
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
          (pullback.snd _ _) ≫ f (ε l) from (Category.assoc _ _ _).trans pullback.condition)
        ((X k).map (pullback.fst _ _).op
          (descentTransportElem (φ := φ)
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w]) x hxover))
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map]))) =
      descentTransportElem (φ := φ)
        (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (π k).app (op W)
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
          (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by rw [Category.assoc, hfstEq]; exact pullback.condition)
        ((X k).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op
          (descentTransportElem (φ := φ)
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w]) x hxover))
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])) := by
    intro l
    refine cast_eq_iff_heq.mpr ((Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift (HEq ((descentTransportElem (φ := φ)
        (w := show ((pullback.fst _ _ ≫ (π k).app (op W)
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
          (pullback.snd _ _) ≫ f (ε l) from (Category.assoc _ _ _).trans pullback.condition)
        ((X k).map (pullback.fst _ _).op
          (descentTransportElem (φ := φ)
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w]) x hxover))
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])))) (descentTransportElem (φ := φ)
        (w := show ((pullback.fst qR' (f (ε l)) ≫ (π k).app (op W)
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
          (pullback.snd qR' (f (ε l))) ≫ f (ε l) from by rw [Category.assoc, ← h']; exact pullback.condition)
        ((X k).map (pullback.fst qR' (f (ε l))).op
          (descentTransportElem (φ := φ)
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w]) x hxover))
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])))))) (ULift.up (PLift.up (HEq.refl _))) hfstEq).down.down)
  have hchain : ∀ l : K, descentTransportElem (φ := φ)
        (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (π k).app (op W)
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
          (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by rw [Category.assoc, hfstEq]; exact pullback.condition)
        ((X k).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op
          (descentTransportElem (φ := φ)
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w]) x hxover))
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])) =
      descentTransportElem (φ := φ)
        (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (π i).app (op W) x) ≫ f i) =
          (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by rw [Category.assoc]; exact pullback.condition)
        ((X i).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op x)
        (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])) := by
    intro l
    calc descentTransportElem (φ := φ)
          (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (π k).app (op W)
              (descentTransportElem (φ := φ)
                (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                  rw [Category.assoc, Category.assoc, w]) x hxover)) ≫ f k) =
            (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
            rw [Category.assoc, hfstEq]; exact pullback.condition)
          ((X k).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op
            (descentTransportElem (φ := φ)
              (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                rw [Category.assoc, Category.assoc, w]) x hxover))
          (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map]))
        = descentTransportElem (φ := φ)
            (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ h)) ≫ f k) =
              (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc, ← hπt, hfstEq]; exact pullback.condition)
            ((X k).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op
              (descentTransportElem (φ := φ)
                (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
                  rw [Category.assoc, Category.assoc, w]) x hxover))
            (descentOver_map _ _ (descentTransportElem_over (hφ_snd := hφ_snd) _ _ hxover)) :=
          descentTransportElem_congr₂ (congrArg (pullback.fst _ _ ≫ ·) hπt) rfl rfl _ _ _ _
      _ = descentTransportElem (φ := φ)
            (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ h)) ≫ f k) =
              (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc, ← hπt, hfstEq]; exact pullback.condition)
            (descentTransportElem (φ := φ)
              (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ g)) ≫ f i) =
                (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ h)) ≫ f k from by
                simp only [Category.assoc, w])
              ((X i).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op x)
              (descentOver_map _ _ hxover))
            (descentTransportElem_over (hφ_snd := hφ_snd) _ _ (descentOver_map _ _ hxover)) :=
          descentTransportElem_congr₂ rfl rfl
            (descentTransportElem_nat (hφ_nat := hφ_nat) (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)))
            (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by
              rw [Category.assoc, Category.assoc, w])
            x hxover (descentOver_map _ _ hxover)).symm _ _ _ _
      _ = descentTransportElem (φ := φ)
            (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ g)) ≫ f i) =
              (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc, ← hπx]; exact pullback.condition)
            ((X i).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op x)
            (descentOver_map _ _ hxover) :=
          descentTransportElem_comp (hφ_snd := hφ_snd) (hφ_comp := hφ_comp)
            (w₁ := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ g)) ≫ f i) =
              (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ h)) ≫ f k from by
              simp only [Category.assoc, w])
            (w₂ := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (t ≫ h)) ≫ f k) =
              (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc, ← hπt, hfstEq]; exact pullback.condition) ((X i).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op x) (descentOver_map _ _ hxover)
      _ = descentTransportElem (φ := φ)
            (w := show ((pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l)) ≫ (π i).app (op W) x) ≫ f i) =
              (pullback.snd ((π i).app (op W) x ≫ f i) (f (ε l))) ≫ f (ε l) from by
              rw [Category.assoc]; exact pullback.condition)
            ((X i).map (pullback.fst ((π i).app (op W) x ≫ f i) (f (ε l))).op x)
            (descentOver_map _ _ (by rw [yonedaEquiv_yoneda_map])) :=
          descentTransportElem_congr₂ (congrArg (pullback.fst _ _ ≫ ·) hπx.symm) rfl rfl
            _ _ _ _
  apply Sigma.ext
  · exact hfstEq
  · refine (Subtype.heq_iff_coe_heq (congrArg (fun q => ∀ k : K, {x : (X (ε k)).obj (op (pullback q (f (ε k)))) // (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))}) hfstEq) ?_).mpr ?_
    · exact congr_arg_heq (fun q => fun s : ∀ k : K, {x : (X (ε k)).obj (op (pullback q (f (ε k)))) // (π (ε k)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k))))} => ∀ k l : K, descentTransportElem (f := f) (X := X) (π := π) (φ := φ) (w := show (pullback.fst _ _ ≫ pullback.snd q (f (ε k))) ≫ f (ε k) = pullback.snd _ _ ≫ f (ε l) from by rw [Category.assoc]; exact pullback.condition) ((X (ε k)).map (pullback.fst _ _).op (s k).1) (descentOver_map (pullback.fst _ _) _ (s k).2) = (X (ε l)).map (pullback.lift (pullback.fst _ _ ≫ pullback.fst q (f (ε k))) (pullback.snd _ _) (by simp only [Category.assoc, pullback.condition])).op (s l).1) hfstEq
    · refine (Equiv.cast_eq_iff_heq (congrArg (fun q => ∀ k_1 : K, {x : (X (ε k_1)).obj (op (pullback q (f (ε k_1)))) // (π (ε k_1)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k_1))))}) hfstEq)).mp ?_
      funext l
      have hcastapp : (((cast (congrArg (fun q => ∀ k_1 : K, {x : (X (ε k_1)).obj (op (pullback q (f (ε k_1)))) // (π (ε k_1)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k_1))))}) hfstEq) ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k (op W) (descentTransportElem (φ := φ) (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by rw [Category.assoc, Category.assoc, w]) x hxover)).2.1)) l).1) = cast (congrArg (fun q => (X (ε l)).obj (op (pullback q (f (ε l))))) hfstEq) (((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k (op W) (descentTransportElem (φ := φ) (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by rw [Category.assoc, Category.assoc, w]) x hxover)).2.1) l).1 :=
        (Eq.rec (motive := fun qR' h' => ULift.{u, 0} (PLift ((((cast (congrArg (fun q => ∀ k_1 : K, {x : (X (ε k_1)).obj (op (pullback q (f (ε k_1)))) // (π (ε k_1)).app _ x = yonedaEquiv (yoneda.map (pullback.snd q (f (ε k_1))))}) h') ((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k (op W) (descentTransportElem (φ := φ) (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by rw [Category.assoc, Category.assoc, w]) x hxover)).2.1)) l).1) = cast (congrArg (fun q => (X (ε l)).obj (op (pullback q (f (ε l))))) h') (((glueMapApp (f := f) (X := X) (π := π) (φ := φ) (hφ_snd := hφ_snd) (hφ_nat := hφ_nat) (hφ_comp := hφ_comp) (K := K) (ε := ε) k (op W) (descentTransportElem (φ := φ) (w := show ((t ≫ g) ≫ f i) = ((t ≫ h) ≫ f k) from by rw [Category.assoc, Category.assoc, w]) x hxover)).2.1) l).1))) (ULift.up (PLift.up rfl)) hfstEq).down.down
      apply Subtype.ext
      simp only [Equiv.cast_apply]
      exact hcastapp.trans ((hcast l).trans (hchain l))
end HodgeAtoms.Stack

