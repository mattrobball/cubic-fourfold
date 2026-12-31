module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOverASheafOfSets

public section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.SheafOfSets Stacks.Sites.Elements

namespace HodgeAtoms

universe u

section Forget

variable {C : Type u} [SmallCategory C]

/-- Elements of a composite with a map of presheaves of abelian groups. -/
theorem forgetAbelian_comp_app {P : Cᵒᵖ ⥤ Type u} {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (a : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F) (f : F ⟶ F') (X : Cᵒᵖ)
    (p : P.obj X) :
    (a ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map f).app X p = f.app X (a.app X p) := rfl

/-- Elements of a map of presheaves of sets which factors through a map of presheaves of abelian
groups. -/
theorem app_app_of_comp_eq {P : Cᵒᵖ ⥤ Type u} {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    {a : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F} {f : F ⟶ F'}
    {x : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F'}
    (h : a ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map f = x) (X : Cᵒᵖ) (p : P.obj X) :
    f.app X (a.app X p) = x.app X p := by
  subst h
  rfl

theorem forgetAbelian_comp_ext {P : Cᵒᵖ ⥤ Type u} {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    {a : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F} {f g : F ⟶ F'}
    (h : ∀ (X : Cᵒᵖ) (p : P.obj X), f.app X (a.app X p) = g.app X (a.app X p)) :
    a ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map f =
      a ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map g := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  exact h X

/-- Naturality of a map from a presheaf of sets to a presheaf of abelian groups, on elements. -/
theorem forgetAbelian_naturality {P : Cᵒᵖ ⥤ Type u} {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (a : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F) {X Y : Cᵒᵖ} (d : X ⟶ Y)
    (p : P.obj X) : a.app Y (P.map d p) = F.map d (a.app X p) :=
  ConcreteCategory.congr_hom (a.naturality d) p

/-- Naturality of a map of presheaves of abelian groups, on elements. -/
theorem abelian_naturality {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : F ⟶ F') {X Y : Cᵒᵖ}
    (d : X ⟶ Y) (y : F.obj X) : f.app Y (F.map d y) = F'.map d (f.app X y) :=
  ConcreteCategory.congr_hom (f.naturality d) y

end Forget

section Unit

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The free abelian sheaf on the one-point presheaf. -/
noncomputable abbrev pointSheaf : Sheaf J AddCommGrpCat.{u} :=
  (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj ((Functor.const _).obj PUnit.{u + 1})

/-- The map out of the free abelian sheaf on a presheaf of sets given by a map of presheaves of
sets. -/
noncomputable def ofElements {P : Cᵒᵖ ⥤ Type u} {F : Sheaf J AddCommGrpCat.{u}}
    (x : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F.obj) :
    (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj P ⟶ F :=
  ((Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv P F).symm x

/-- The elements of the free abelian sheaf on a presheaf of sets. -/
noncomputable def freeUnit (P : Cᵒᵖ ⥤ Type u) :
    P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj
      ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj P).obj :=
  (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv P _ (𝟙 _)

variable (K : Sheaf J (Type u))

/-- The tautological map from the point sheaf on the site of elements of `K` to the restriction
of the free abelian sheaf on `K`. -/
noncomputable def tautologicalUnit :
    pointSheaf (localizedTopology J K) ⟶ (inverseImage J K).obj (freeAbelianSheafOn J K) :=
  ofElements (localizedTopology J K)
    ((elementsHomEquiv K.obj (Stacks.CategoryTheory.Presheaf.forgetAbelian.obj
      (freeAbelianSheafOn J K).obj)).symm (freeUnit J K.obj))

/-- The map `j_!(ℤ) ⟶ ℤ_K` adjoint to the tautological map is an isomorphism. -/
theorem isIso_tautologicalUnit_adjoint :
    IsIso (((extensionByZeroAdjunction J K).homEquiv _ _).symm (tautologicalUnit J K)) := by
  let c : (corepFunctor J K).CorepresentableBy
      ((extensionByZero J K).obj (pointSheaf (localizedTopology J K))) :=
    ((extensionByZeroFreeAdjunction J K).corepresentableBy
      ((Functor.const _).obj PUnit.{u + 1})).ofIso
    (NatIso.ofComponents
      (fun F => (elementsHomEquiv K.obj
        (Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F.obj)).toIso)
      (fun _ => by ext θ; rfl))
  have h : ((extensionByZeroAdjunction J K).homEquiv _ _).symm (tautologicalUnit J K) =
      (c.uniqueUpToIso (corepByFreeAbelianSheaf J K)).hom := by
    apply c.homEquiv.injective
    have h1 : c.homEquiv (c.uniqueUpToIso (corepByFreeAbelianSheaf J K)).hom =
        freeUnit J K.obj := by
      change c.homEquiv (c.homEquiv.symm
        ((corepByFreeAbelianSheaf J K).homEquiv (𝟙 _))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h1]
    change elementsHomEquiv K.obj (Stacks.CategoryTheory.Presheaf.forgetAbelian.obj
      (freeAbelianSheafOn J K).obj) ((extensionByZeroFreeAdjunction J K).homEquiv _ _
      (((extensionByZeroAdjunction J K).homEquiv _ _).symm (tautologicalUnit J K))) = _
    unfold extensionByZeroFreeAdjunction
    rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    have hc : (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj
        (localizedTopology J K)).homEquiv _ _ (tautologicalUnit J K) =
        Stacks.CategoryTheory.Presheaf.freeAbelianAdj.homEquiv _ _
          ((sheafificationAdjunction (localizedTopology J K) AddCommGrpCat.{u}).homEquiv _ _
            (tautologicalUnit J K)) := by
      exact DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
        Stacks.CategoryTheory.Presheaf.freeAbelianAdj
        (sheafificationAdjunction (localizedTopology J K) AddCommGrpCat.{u})) _) _) _
    refine (Equiv.eq_symm_apply (elementsHomEquiv K.obj _)).1 ?_
    refine (congrArg (fun t => Stacks.CategoryTheory.Presheaf.freeAbelianAdj.homEquiv _ _
      ((sheafificationAdjunction (localizedTopology J K) AddCommGrpCat.{u}).homEquiv _ _ t))
      (Equiv.apply_symm_apply ((extensionByZeroAdjunction J K).homEquiv _ _)
        (tautologicalUnit J K))).trans ?_
    exact hc.symm.trans (Equiv.apply_symm_apply _ _)
  rw [h]
  infer_instance

/-- The map out of the free abelian sheaf given by `x` restricts to `x`. -/
theorem freeUnit_comp_ofElements {P : Cᵒᵖ ⥤ Type u} {F : Sheaf J AddCommGrpCat.{u}}
    (x : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F.obj) :
    freeUnit J P ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map (ofElements J x).hom = x := by
  have := (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_right
    (𝟙 _) (ofElements J x)
  rw [Category.id_comp] at this
  exact this.symm.trans (Equiv.apply_symm_apply _ _)

/-- A map out of the free abelian sheaf on `P` takes the value `x(p)` at the element `p`. -/
theorem ofElements_freeUnit {P : Cᵒᵖ ⥤ Type u} {F : Sheaf J AddCommGrpCat.{u}}
    (x : P ⟶ Stacks.CategoryTheory.Presheaf.forgetAbelian.obj F.obj) (X : Cᵒᵖ) (p : P.obj X) :
    (ofElements J x).hom.app X ((freeUnit J P).app X p) = x.app X p :=
  app_app_of_comp_eq (freeUnit_comp_ofElements J x) X p

/-- Two maps out of the free abelian sheaf on `P` agree if they agree on the elements of `P`. -/
theorem hom_ext_freeUnit {P : Cᵒᵖ ⥤ Type u} {F : Sheaf J AddCommGrpCat.{u}}
    {f g : (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj P ⟶ F}
    (h : ∀ (X : Cᵒᵖ) (p : P.obj X), f.hom.app X ((freeUnit J P).app X p) =
      g.hom.app X ((freeUnit J P).app X p)) : f = g := by
  apply ((Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv P F).injective
  have hh : ∀ f : (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).obj P ⟶ F,
      (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv P F f =
        freeUnit J P ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map f.hom := fun f => by
    have := (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_right
      (𝟙 _) f
    rw [Category.id_comp] at this
    exact this
  rw [hh, hh]
  exact forgetAbelian_comp_ext h

/-- The free abelian sheaf functor on the elements of a presheaf of sets. -/
theorem freeAbelianSheaf_map_freeUnit {P Q : Cᵒᵖ ⥤ Type u} (m : P ⟶ Q) (X : Cᵒᵖ)
    (p : P.obj X) :
    ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).map m).hom.app X
      ((freeUnit J P).app X p) = (freeUnit J Q).app X (m.app X p) := by
  have h : freeUnit J P ≫ Stacks.CategoryTheory.Presheaf.forgetAbelian.map
      ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).map m).hom = m ≫ freeUnit J Q := by
    have h1 := (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_right
      (𝟙 _) ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf J).map m)
    have h2 := (Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_left
      m (𝟙 _)
    rw [Category.id_comp] at h1
    rw [Category.comp_id] at h2
    exact h1.symm.trans h2
  exact (app_app_of_comp_eq h X p).trans rfl

/-- The map out of the point sheaf given by a compatible family of sections. -/
noncomputable def ofSections {F : Sheaf J AddCommGrpCat.{u}} (s : ∀ X, F.obj.obj X)
    (hs : ∀ ⦃X Y : Cᵒᵖ⦄ (t : X ⟶ Y), F.obj.map t (s X) = s Y) : pointSheaf J ⟶ F :=
  ofElements J
    { app := fun X => ↾fun _ => s X
      naturality := fun X Y t => by
        apply ConcreteCategory.hom_ext
        intro x
        exact (hs t).symm }

theorem ofSections_freeUnit {F : Sheaf J AddCommGrpCat.{u}} (s : ∀ X, F.obj.obj X)
    (hs : ∀ ⦃X Y : Cᵒᵖ⦄ (t : X ⟶ Y), F.obj.map t (s X) = s Y) (X : Cᵒᵖ)
    (x : ((Functor.const Cᵒᵖ).obj PUnit.{u + 1}).obj X) :
    (ofSections J s hs).hom.app X ((freeUnit J _).app X x) = s X :=
  ofElements_freeUnit J _ X x

/-- The tautological map takes the value `x` at the object `(X, x)`. -/
theorem tautologicalUnit_freeUnit (X : (CostructuredArrow (yoneda (C := C)) K.obj)ᵒᵖ)
    (x : ((Functor.const _).obj PUnit.{u + 1}).obj X) :
    (tautologicalUnit J K).hom.app X ((freeUnit (localizedTopology J K) _).app X x) =
      (freeUnit J K.obj).app (op X.unop.left) (yonedaEquiv X.unop.hom) :=
  ofElements_freeUnit _ _ X x

end Unit

end HodgeAtoms
