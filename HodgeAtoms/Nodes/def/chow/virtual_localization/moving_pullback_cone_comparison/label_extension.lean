module

public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.StackificationModulesAnyUniverse
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u' v' r s

set_option backward.isDefEq.respectTransparency false

/-- Extend a module from the original arrows to labelled arrows. Each arrow
factors uniquely as a label at its source followed by an original arrow.
The restriction along a label is specified by a linear operator. -/
theorem exists_module_of_label_factorization
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (T : C ⥤ D) (R : Dᵒᵖ ⥤ RingCat.{r}) (M : PresheafOfModules.{s} (T.op ⋙ R))
    (G : C → Type w)
    (d : ∀ x, G x → (T.obj x ⟶ T.obj x))
    (ρ : ∀ x, G x → (M.obj (op x) ⟶ M.obj (op x)))
    (base : ∀ x g, R.map (d x g).op = 𝟙 _)
    (unit : ∀ x, ∃ g, d x g = 𝟙 _ ∧ ρ x g = 𝟙 _)
    (mul : ∀ x g h, ∃ k, d x k = d x g ≫ d x h ∧ ρ x k = ρ x h ≫ ρ x g)
    (move : ∀ {x y} (f : x ⟶ y) h, ∃ g,
      T.map f ≫ d y h = d x g ≫ T.map f ∧
      ∀ z, M.map f.op (ρ y h z) = ρ x g (M.map f.op z))
    (fact : ∀ {x y} (k : T.obj x ⟶ T.obj y), ∃ (g : G x) (f : x ⟶ y),
      k = d x g ≫ T.map f)
    (uniq : ∀ {x y} (g h : G x) (f l : x ⟶ y),
      d x g ≫ T.map f = d x h ≫ T.map l → g = h ∧ f = l) :
    ∃ (N : PresheafOfModules.{s} ((inducedFunctor T.obj).op ⋙ R))
      (i : M ≅ (PresheafOfModules.pushforward₀
        (Stacks.CategoryTheory.Functor.toInducedCategory T) _).obj N),
      ∀ x g (v : M.obj (op x)),
        N.map (InducedCategory.homMk (F := T.obj) (X := x) (Y := x) (d x g)).op
          (i.hom.app (op x) v) = i.hom.app (op x) (ρ x g v) := by
  classical
  have hfact : ∀ (x y : C) (k : T.obj x ⟶ T.obj y),
      ∃ (g : G x) (f : x ⟶ y), k = d x g ≫ T.map f :=
    fun x y k => fact (x := x) (y := y) k
  choose label arrow hfac using hfact
  let res {x y : C} (k : T.obj x ⟶ T.obj y) (v : M.obj (op y)) : M.obj (op x) :=
    ρ x (label x y k) (M.restrictₛₗ (arrow x y k).op v)
  have spec {x y : C} (k : T.obj x ⟶ T.obj y) (g : G x) (f : x ⟶ y)
      (h : k = d x g ≫ T.map f) (v : M.obj (op y)) :
      res k v = ρ x g (M.restrictₛₗ f.op v) := by
    obtain ⟨hg, hf⟩ := uniq (label x y k) g (arrow x y k) f
      ((hfac x y k).symm.trans h)
    unfold res
    rw [hg, hf]
  have orig {x y : C} (f : x ⟶ y) (v : M.obj (op y)) :
      res (T.map f) v = M.restrictₛₗ f.op v := by
    obtain ⟨g, hg, he⟩ := unit x
    rw [spec (T.map f) g f (by rw [hg, Category.id_comp]), he]
    rfl
  have ident (x : C) (v : M.obj (op x)) : res (𝟙 (T.obj x)) v = v := by
    rw [← T.map_id x, orig (𝟙 x), op_id]
    exact Stacks.PresheafOfModules.map_id_apply M (op x) v
  have move' {x y : C} (f : x ⟶ y) (h : G y) : ∃ g,
      T.map f ≫ d y h = d x g ≫ T.map f ∧
      ∀ z, M.restrictₛₗ f.op (ρ y h z) = ρ x g (M.restrictₛₗ f.op z) := by
    obtain ⟨g, h1, h2⟩ := move f h
    refine ⟨g, h1, fun z => ?_⟩
    simpa only [PresheafOfModules.restrictₛₗ_apply] using h2 z
  have comp {x y z : C} (k : T.obj x ⟶ T.obj y) (l : T.obj y ⟶ T.obj z)
      (v : M.obj (op z)) : res (k ≫ l) v = res k (res l v) := by
    obtain ⟨g, f, rfl⟩ := fact k
    obtain ⟨h, b, rfl⟩ := fact l
    obtain ⟨j, hj, hρ⟩ := move' f h
    obtain ⟨q, hq, he⟩ := mul x g j
    have hh : (d x g ≫ T.map f) ≫ (d y h ≫ T.map b) = d x q ≫ T.map (f ≫ b) := by
      rw [hq, T.map_comp, Category.assoc, ← Category.assoc (T.map f), hj]
      simp only [Category.assoc]
    rw [spec ((d x g ≫ T.map f) ≫ (d y h ≫ T.map b)) q (f ≫ b) hh]
    rw [spec (d x g ≫ T.map f) g f rfl]
    rw [spec (d y h ≫ T.map b) h b rfl]
    rw [hρ, he, op_comp]
    rw [Stacks.PresheafOfModules.restrictₛₗ_comp_apply M b.op f.op v]
    rfl
  have smul {x y : C} (k : T.obj x ⟶ T.obj y) (a : R.obj (op (T.obj y)))
      (v : M.obj (op y)) : res k (a • v) = R.map k.op a • res k v := by
    obtain ⟨g, f, rfl⟩ := fact k
    simp only [spec (d x g ≫ T.map f) g f rfl]
    rw [op_comp, R.map_comp, base, Category.comp_id]
    refine (congrArg (fun w : M.obj (op x) => ρ x g w)
      ((M.restrictₛₗ f.op).map_smulₛₗ a v)).trans ?_
    exact map_smul (ρ x g).hom _ _
  let RN : (InducedCategory D T.obj)ᵒᵖ ⥤ RingCat.{r} :=
    (inducedFunctor T.obj).op ⋙ R
  let N : PresheafOfModules.{s} RN :=
    { obj := fun x => M.obj (op x.unop)
      map := fun {X Y} f =>
        ModuleCat.ofHom
          (R := RN.obj X)
          (X := (M.obj (op X.unop) : Type s))
          (Y := ((ModuleCat.restrictScalars (RN.map f).hom).obj
            (M.obj (op Y.unop)) : Type s))
          { toFun := fun v => res f.unop.hom v
            map_add' := by
              intro a b
              change res f.unop.hom (a + b) = res f.unop.hom a + res f.unop.hom b
              unfold res
              rw [map_add, map_add]
            map_smul' := by
              intro a v
              change res f.unop.hom (a • v) =
                R.map (f.unop.hom).op a • res f.unop.hom v
              exact smul (x := Y.unop) (y := X.unop) f.unop.hom a v }
      map_id := fun X => by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        change res (𝟙 (T.obj X.unop)) v = v
        exact ident X.unop v
      map_comp := fun {X Y Z} f g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        change res (g.unop.hom ≫ f.unop.hom) v = res g.unop.hom (res f.unop.hom v)
        exact comp g.unop.hom f.unop.hom v }
  let L := Stacks.CategoryTheory.Functor.toInducedCategory T
  let V := (PresheafOfModules.pushforward₀ L RN).obj N
  let i : M ≅ V :=
    { hom := { app := fun x => 𝟙 (M.obj x)
               naturality := fun f => ModuleCat.hom_ext
                 (LinearMap.ext fun v => (orig f.unop v).symm) }
      inv := { app := fun x => 𝟙 (M.obj x)
               naturality := fun f => ModuleCat.hom_ext
                 (LinearMap.ext fun v => orig f.unop v) }
      hom_inv_id := PresheafOfModules.hom_ext (fun _ => Category.id_comp _)
      inv_hom_id := PresheafOfModules.hom_ext (fun _ => Category.id_comp _) }
  refine ⟨N, i, fun x g v => ?_⟩
  change res (d x g) v = ρ x g v
  rw [spec (d x g) g (𝟙 x) (by rw [T.map_id, Category.comp_id]), op_id]
  exact congrArg (fun z : M.obj (op x) => ρ x g z)
    (Stacks.PresheafOfModules.map_id_apply M (op x) v)

end HodgeAtoms.Stack
