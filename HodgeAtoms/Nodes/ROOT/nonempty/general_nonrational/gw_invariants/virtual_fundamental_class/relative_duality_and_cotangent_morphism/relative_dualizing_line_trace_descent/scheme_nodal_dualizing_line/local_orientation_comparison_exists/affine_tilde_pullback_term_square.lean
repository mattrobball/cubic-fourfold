module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsSchemeComparisonMapSections
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.pullback_tilde_map_comp
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.stacks_01MX_proj_chart_comparison_helpers

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

universe u

/-- Transport of a pulled-back global section along an equality of morphisms. -/
private theorem pullbackCongr_inv_app_pullbackSections {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).inv.app M).app ⊤ (Scheme.Hom.pullbackSections g M ⊤ s) =
      Scheme.Hom.pullbackSections f M ⊤ s := by
  subst h
  simp [pullbackCongr]

/-- The affine base change of an associated sheaf sends the pulled-back section of `b`
to the section of `1 ⊗ b`. -/
private theorem tildePullbackOneStep_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (N : ModuleCat.{u} A) (b : N) :
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
        (tilde.functor (CommRingCat.of B)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (tilde N) ⊤ (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] N)) ⊤
      ((1 : B) ⊗ₜ[A] b) := by
  have h1 := pullbackTildeMapCompAppTop (CommRingCat.ofHom (algebraMap A B))
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom (𝟙 _) b
  have hc : (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
      tilde.map (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom ≫ 𝟙 _ =
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
      (tilde.functor (CommRingCat.of B)).map (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom := by
    erw [Category.comp_id]
    rfl
  refine (congrArg (fun f => f.app ⊤ (Scheme.Hom.pullbackSections
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) (tilde N) ⊤
      (tilde.toOpen (R := CommRingCat.of A) N ⊤ b))) hc).symm.trans (h1.trans ?_)
  exact congrArg (fun y => tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] N)) ⊤ y)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N (1 : B) b)

/-- On the pulled-back global section of `b`, the two-step affine base change of an
associated sheaf (along `A → B` and then `B → D`) gives the section `1 ⊗ (1 ⊗ b)`. -/
private theorem tildePullbackTwoStep_apply {A B D : Type u} [CommRing A] [CommRing B]
    [CommRing D] [Algebra A B] [Algebra B D] (ϕ : A →+* D)
    (h : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom ϕ))
    (N : ModuleCat.{u} A) (b : N) :
    ((pullbackCongr h).inv.app ((tilde.functor (CommRingCat.of A)).obj N) ≫
        (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv.app
            ((tilde.functor (CommRingCat.of A)).obj N) ≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap B D)))).map
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
            (tilde.functor (CommRingCat.of B)).map
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap B D))).hom.app (ModuleCat.of B (B ⊗[A] N)) ≫
        (tilde.functor (CommRingCat.of D)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of B (B ⊗[A] N))).hom).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
        ((tilde.functor (CommRingCat.of A)).obj N) ⊤
        (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
    tilde.toOpen (R := CommRingCat.of D) (ModuleCat.of D (D ⊗[B] (B ⊗[A] N))) ⊤
      ((1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] b)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap B D))
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let α := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
    (tilde.functor (CommRingCat.of B)).map (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom
  let β := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap B D))).hom.app (ModuleCat.of B (B ⊗[A] N)) ≫
    (tilde.functor (CommRingCat.of D)).map
      (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of B (B ⊗[A] N))).hom
  have stepA : ((pullbackCongr h).inv.app ((tilde.functor (CommRingCat.of A)).obj N)).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
        ((tilde.functor (CommRingCat.of A)).obj N) ⊤
        (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
      Scheme.Hom.pullbackSections (f ≫ g) ((tilde.functor (CommRingCat.of A)).obj N) ⊤
        (tilde.toOpen (R := CommRingCat.of A) N ⊤ b) :=
    pullbackCongr_inv_app_pullbackSections h _ _
  have stepB := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections f g α β ⊤
    (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)
  have stepC : α.app ⊤ (Scheme.Hom.pullbackSections g (tilde N) ⊤ (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (B ⊗[A] N)) ⊤ ((1 : B) ⊗ₜ[A] b) :=
    tildePullbackOneStep_apply N b
  have stepD := tildePullbackOneStep_apply (B := D) (ModuleCat.of B (B ⊗[A] N))
    ((1 : B) ⊗ₜ[A] b)
  erw [Stacks.AlgebraicGeometry.Scheme.Modules.comp_app_apply, stepA, stepB, stepC]
  exact stepD

/-- Transport of a pulled-back global section along an equality of morphisms (forward). -/
private theorem pullbackCongr_hom_app_pullbackSections {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤ (Scheme.Hom.pullbackSections f M ⊤ s) =
      Scheme.Hom.pullbackSections g M ⊤ s := by
  subst h
  simp [pullbackCongr]

/-- The two-step affine base change through `C`, reached from `Spec ϕ` through the
square `hh`, followed by a map `k`, on the pulled-back global section of `b`. -/
private theorem tildePullbackTwoStep_apply_square {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    (ϕ : A →+* D)
    (h : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom ϕ))
    (hh : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C)))
    (N : ModuleCat.{u} A) (b : N) {P : (Spec (CommRingCat.of D)).Modules}
    (k : (tilde.functor (CommRingCat.of D)).obj (ModuleCat.of D (D ⊗[C] (C ⊗[A] N))) ⟶ P) :
    ((pullbackCongr h).inv.app ((tilde.functor (CommRingCat.of A)).obj N) ≫
      (pullbackCongr hh).hom.app ((tilde.functor (CommRingCat.of A)).obj N) ≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap C D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A C)))).inv.app
            ((tilde.functor (CommRingCat.of A)).obj N) ≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap C D)))).map
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A C))).hom.app N ≫
            (tilde.functor (CommRingCat.of C)).map
              (ModuleCat.extendScalarsAlgebraMapIso (S := C) N).hom) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap C D))).hom.app (ModuleCat.of C (C ⊗[A] N)) ≫
        (tilde.functor (CommRingCat.of D)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of C (C ⊗[A] N))).hom) ≫
        k).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map (CommRingCat.ofHom ϕ))
        ((tilde.functor (CommRingCat.of A)).obj N) ⊤
        (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
    k.app ⊤ (tilde.toOpen (R := CommRingCat.of D) (ModuleCat.of D (D ⊗[C] (C ⊗[A] N))) ⊤
      ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] b))) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap C D))
  let g := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let α := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A C))).hom.app N ≫
    (tilde.functor (CommRingCat.of C)).map (ModuleCat.extendScalarsAlgebraMapIso (S := C) N).hom
  let β := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap C D))).hom.app (ModuleCat.of C (C ⊗[A] N)) ≫
    (tilde.functor (CommRingCat.of D)).map
      (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of C (C ⊗[A] N))).hom
  have stepA := pullbackCongr_inv_app_pullbackSections h ((tilde.functor (CommRingCat.of A)).obj N)
    (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)
  have stepA' := pullbackCongr_hom_app_pullbackSections hh
    ((tilde.functor (CommRingCat.of A)).obj N) (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)
  have stepB := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections f g α β ⊤
    (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)
  have stepC : α.app ⊤ (Scheme.Hom.pullbackSections g (tilde N) ⊤
      (tilde.toOpen (R := CommRingCat.of A) N ⊤ b)) =
      tilde.toOpen (R := CommRingCat.of C) (ModuleCat.of C (C ⊗[A] N)) ⊤ ((1 : C) ⊗ₜ[A] b) :=
    tildePullbackOneStep_apply N b
  have stepD := tildePullbackOneStep_apply (B := D) (ModuleCat.of C (C ⊗[A] N))
    ((1 : C) ⊗ₜ[A] b)
  erw [Stacks.AlgebraicGeometry.Scheme.Modules.comp_app_apply, stepA, Stacks.AlgebraicGeometry.Scheme.Modules.comp_app_apply, stepA',
    Stacks.AlgebraicGeometry.Scheme.Modules.comp_app_apply, stepB, stepC, stepD]

/-- Transitivity of the affine base change of associated sheaves around a commutative
square of ring maps `A → B → D`, `A → C → D`: the two-step base change through `B`
equals the two-step base change through `C` followed by an isomorphism `τ` of
`D`-modules sending `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
theorem tildePullbackTwoStep_square {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    (hh : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C)))
    (N : ModuleCat.{u} A)
    (τ : ModuleCat.of D (D ⊗[C] (C ⊗[A] N)) ≅ ModuleCat.of D (D ⊗[B] (B ⊗[A] N)))
    (hτ : ∀ m : N, τ.hom ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) = (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).inv.app
            ((tilde.functor (CommRingCat.of A)).obj N) ≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap B D)))).map
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
            (tilde.functor (CommRingCat.of B)).map
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap B D))).hom.app (ModuleCat.of B (B ⊗[A] N)) ≫
        (tilde.functor (CommRingCat.of D)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of B (B ⊗[A] N))).hom =
      (pullbackCongr hh).hom.app ((tilde.functor (CommRingCat.of A)).obj N) ≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap C D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A C)))).inv.app
            ((tilde.functor (CommRingCat.of A)).obj N) ≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap C D)))).map
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A C))).hom.app N ≫
            (tilde.functor (CommRingCat.of C)).map
              (ModuleCat.extendScalarsAlgebraMapIso (S := C) N).hom) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap C D))).hom.app (ModuleCat.of C (C ⊗[A] N)) ≫
        (tilde.functor (CommRingCat.of D)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of C (C ⊗[A] N))).hom) ≫
        (tilde.functor (CommRingCat.of D)).map τ.hom := by
  let ϕ : A →+* D := (algebraMap B D).comp (algebraMap A B)
  have h : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom ϕ) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← cancel_epi ((pullbackCongr h).inv.app ((tilde.functor (CommRingCat.of A)).obj N))]
  apply pullbackTildeHomEq ϕ
  intro b
  have hL := tildePullbackTwoStep_apply ϕ h N b
  have hR := tildePullbackTwoStep_apply_square ϕ h hh N b
    ((tilde.functor (CommRingCat.of D)).map τ.hom)
  refine hL.trans (hR.trans ?_).symm
  have hmap := congrArg
    (fun g : (ModuleCat.of D (D ⊗[C] (C ⊗[A] N)) : ModuleCat.{u} (CommRingCat.of D)) ⟶ _ =>
      g ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] b)))
    (tilde.toOpen_map_app (R := CommRingCat.of D) τ.hom ⊤)
  refine hmap.trans ?_
  exact congrArg (fun z => tilde.toOpen (R := CommRingCat.of D)
    (ModuleCat.of D (D ⊗[B] (B ⊗[A] N))) ⊤ z) (hτ b)

/-- Pullback along `k₁` and then transport along `k₁ = k₂`, for a map out of a pullback. -/
private theorem pullbackComp_inv_map_pullbackCongr {Z X W : Scheme.{u}} {k₁ k₂ : Z ⟶ X}
    (g : X ⟶ W) (hk : k₁ = k₂) (E : W.Modules) {N : X.Modules} (e : (pullback g).obj E ⟶ N) :
    (pullbackComp k₁ g).inv.app E ≫ (pullback k₁).map e ≫ (pullbackCongr hk).hom.app N =
      (pullbackCongr (by rw [hk] : k₁ ≫ g = k₂ ≫ g)).hom.app E ≫
        (pullbackComp k₂ g).inv.app E ≫ (pullback k₂).map e := by
  subst hk
  simp [pullbackCongr]

/-- Two-step pullback of an identification `e : g^* E ≅ N` around a commutative square
`a₁ ≫ b₁ = a₂ ≫ b₂`, given the corresponding identity `hT` for the two-step pullback of `N`. -/
private theorem pullbackTwoStep_square_generic {Z Y₁ Y₂ X W : Scheme.{u}}
    (a₁ : Z ⟶ Y₁) (b₁ : Y₁ ⟶ X) (a₂ : Z ⟶ Y₂) (b₂ : Y₂ ⟶ X) (g : X ⟶ W)
    (hh : a₁ ≫ b₁ = a₂ ≫ b₂) (hg : a₁ ≫ b₁ ≫ g = a₂ ≫ b₂ ≫ g)
    {E : W.Modules} {N : X.Modules} (e : (pullback g).obj E ≅ N)
    {N₁ : Y₁.Modules} (t₁ : (pullback b₁).obj N ≅ N₁)
    {N₂ : Y₂.Modules} (t₂ : (pullback b₂).obj N ≅ N₂)
    {O₁ O₂ : Z.Modules} (s₁ : (pullback a₁).obj N₁ ≅ O₁) (s₂ : (pullback a₂).obj N₂ ≅ O₂)
    (τ : O₂ ≅ O₁)
    (hT : (pullbackComp a₁ b₁).inv.app N ≫ (pullback a₁).map t₁.hom ≫ s₁.hom =
      (pullbackCongr hh).hom.app N ≫
        ((pullbackComp a₂ b₂).inv.app N ≫ (pullback a₂).map t₂.hom ≫ s₂.hom) ≫ τ.hom) :
    (pullbackComp a₁ (b₁ ≫ g)).symm.app E ≪≫
        (pullback a₁).mapIso ((pullbackComp b₁ g).symm.app E ≪≫ (pullback b₁).mapIso e ≪≫ t₁) ≪≫
        s₁ =
      (pullbackCongr hg).app E ≪≫
        ((pullbackComp a₂ (b₂ ≫ g)).symm.app E ≪≫
          (pullback a₂).mapIso ((pullbackComp b₂ g).symm.app E ≪≫ (pullback b₂).mapIso e ≪≫ t₂) ≪≫
          s₂) ≪≫ τ := by
  have nat₁ : (pullbackComp a₁ b₁).inv.app ((pullback g).obj E) ≫
      (pullback a₁).map ((pullback b₁).map e.hom) =
      (pullback (a₁ ≫ b₁)).map e.hom ≫ (pullbackComp a₁ b₁).inv.app N := by
    simp
  have nat₂ : (pullbackComp a₂ b₂).inv.app ((pullback g).obj E) ≫
      (pullback a₂).map ((pullback b₂).map e.hom) =
      (pullback (a₂ ≫ b₂)).map e.hom ≫ (pullbackComp a₂ b₂).inv.app N := by
    simp
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc a₁ b₁ g E,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc a₂ b₂ g E,
    reassoc_of% nat₁, reassoc_of% nat₂, hT,
    reassoc_of% (pullbackComp_inv_map_pullbackCongr g hh E e.hom)]
  simp [pullbackCongr, eqToHom_app]

/-- The affine pullback term (pullback of a chart identification `e : g^* E ≅ M~` along
`Spec (A → B)`, then the associated-sheaf base change) taken twice around a commutative square
of ring maps `A → B → D`, `A → C → D`: the route through `B` equals the transport along the
equality of the composite chart maps, then the route through `C`, then the associated sheaf of an
isomorphism `τ` of `D`-modules sending `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
theorem affineTildePullbackTerm_square {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    {W : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ W) {E : W.Modules} {M : ModuleCat.{u} A}
    (e : (pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M)
    (hh : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C)))
    (hg : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ g)
    (τ : ModuleCat.of D (D ⊗[C] (C ⊗[A] M)) ≅ ModuleCat.of D (D ⊗[B] (B ⊗[A] M)))
    (hτ : ∀ m : M, τ.hom ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) = (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B D)))
        (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap B D)))).mapIso
        ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
          (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap B D))).app (ModuleCat.of B (B ⊗[A] M)) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of B (B ⊗[A] M))) =
    (pullbackCongr hg).app E ≪≫
      ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap C D)))
        (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ g)).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap C D)))).mapIso
        ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A C))) g).symm.app E ≪≫
          (pullback (Spec.map (CommRingCat.ofHom (algebraMap A C)))).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap A C))).app M ≪≫
          (tilde.functor (CommRingCat.of C)).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := C) M)) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap C D))).app (ModuleCat.of C (C ⊗[A] M)) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of C (C ⊗[A] M)))) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso τ :=
  pullbackTwoStep_square_generic _ _ _ _ g hh hg e
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) M))
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A C))).app M ≪≫
      (tilde.functor (CommRingCat.of C)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := C) M))
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap B D))).app (ModuleCat.of B (B ⊗[A] M)) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of B (B ⊗[A] M))))
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap C D))).app (ModuleCat.of C (C ⊗[A] M)) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := D) (ModuleCat.of C (C ⊗[A] M))))
    ((tilde.functor (CommRingCat.of D)).mapIso τ)
    (tildePullbackTwoStep_square hh M τ hτ)

/-- The chart pullback term is natural in the module: changing the target module by
an isomorphism `u` changes the base-changed target by the base change of `u`. -/
theorem affineTildePullbackTerm_mapIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {W : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ W) {E : W.Modules}
    {M N : ModuleCat.{u} A}
    (e : (pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M) (u : M ≅ N) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (e ≪≫ (tilde.functor (CommRingCat.of A)).mapIso u) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app N ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) N) =
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (u.toLinearEquiv.baseChange A B M N).toModuleIso := by
  have h1 : (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((tilde.functor (CommRingCat.of A)).map u.hom) ≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app N =
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
      (tilde.functor (CommRingCat.of B)).map
        ((ModuleCat.extendScalars (algebraMap A B)).map u.hom) :=
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).hom.naturality u.hom
  have h2 : (tilde.functor (CommRingCat.of B)).map
        ((ModuleCat.extendScalars (algebraMap A B)).map u.hom) ≫
      (tilde.functor (CommRingCat.of B)).map (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom =
      (tilde.functor (CommRingCat.of B)).map (ModuleCat.extendScalarsAlgebraMapIso (S := B) M).hom ≫
      (tilde.functor (CommRingCat.of B)).map
        (u.toLinearEquiv.baseChange A B M N).toModuleIso.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      ModuleCat.extendScalarsAlgebraMapIso_hom_naturality]
    rfl
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% h1, h2]

/-- The chart pullback term commutes with a pullback congruence of the chart. -/
theorem affineTildePullbackTerm_congr {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {W : Scheme.{u}} {g g' : Spec (CommRingCat.of A) ⟶ W} (h : g' = g) {E : W.Modules}
    {M : ModuleCat.{u} A}
    (e : (pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M) :
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g').symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        ((pullbackCongr h).app E ≪≫ e) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) M) =
    (pullbackCongr (congrArg (fun k => Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ k) h)).app E ≪≫
      ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) := by
  subst h
  have hr {X' : Scheme.{u}} {k : X' ⟶ W} (hk : k = k) :
      (pullbackCongr hk).app E = Iso.refl _ := Iso.ext (by simp [pullbackCongr])
  rw [hr, hr, Iso.refl_trans, Iso.refl_trans]

/-- Abstract cancellation used for the factor identities. -/
private theorem iso_factor_cancel_aux {C D : Type*} [Category C] [Category D] (G : D ⥤ C)
    {X Y : C} {Z₁ Z₂ Z₃ Z₄ Z₅ : D}
    (P : X ≅ G.obj Z₁) (c : X ≅ Y) (Q : Y ≅ G.obj Z₂) (t : Z₂ ≅ Z₁) (s : Z₁ ≅ Z₃)
    (a₁ : Z₂ ≅ Z₄) (a₂ : Z₄ ≅ Z₅)
    (hP : P = c ≪≫ Q ≪≫ G.mapIso t) :
    (Q ≪≫ G.mapIso a₁) ≪≫ G.mapIso a₂ =
      c.symm ≪≫ (P ≪≫ G.mapIso s) ≪≫ G.mapIso (s.symm ≪≫ t.symm ≪≫ a₁ ≪≫ a₂) := by
  subst hP
  apply Iso.ext
  simp

/-- Two-step factor identity. If the primed term identification over `C` is the
transported unprimed one followed by a module isomorphism `u`, then pulling it back
to `D` and composing with `x'` is the pullback congruence, the two-step transport of
the unprimed identification composed with `x`, and an explicit module isomorphism. -/
theorem affineTildePullbackTerm_factor_square {A B C D : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    {W : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ W) (g' : Spec (CommRingCat.of C) ⟶ W)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ g = g')
    {E : W.Modules} {M : ModuleCat.{u} A} {M' : ModuleCat.{u} C}
    (e : (pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M)
    (e' : (pullback g').obj E ≅ (tilde.functor (CommRingCat.of C)).obj M')
    (u : ModuleCat.of C (C ⊗[A] M) ≅ M')
    (he' : e' = ((pullbackCongr hg'.symm).app E ≪≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A C))) g).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A C)))).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A C))).app M ≪≫
      (tilde.functor (CommRingCat.of C)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := C) M)) ≪≫
      (tilde.functor (CommRingCat.of C)).mapIso u)
    {X : ModuleCat.{u} B} (x : ModuleCat.of B (B ⊗[A] M) ≅ X)
    {X' : ModuleCat.{u} D} (x' : ModuleCat.of D (D ⊗[C] M') ≅ X')
    (hh : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C)))
    (h1 : Spec.map (CommRingCat.ofHom (algebraMap B D)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g) =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ g')
    (τ : ModuleCat.of D (D ⊗[C] (C ⊗[A] M)) ≅ ModuleCat.of D (D ⊗[B] (B ⊗[A] M)))
    (hτ : ∀ m : M, τ.hom ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) = (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) :
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap C D))) g').symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap C D)))).mapIso e' ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap C D))).app M' ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := D) M')) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso x' =
    ((pullbackCongr h1).app E).symm ≪≫
      (((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B D)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)).symm.app E ≪≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap B D)))).mapIso
          (((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
            (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso x) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap B D))).app X ≪≫
        (tilde.functor (CommRingCat.of D)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := D) X)) ≪≫
      (tilde.functor (CommRingCat.of D)).mapIso
        ((x.toLinearEquiv.baseChange B D _ _).toModuleIso.symm ≪≫ τ.symm ≪≫
          (u.toLinearEquiv.baseChange C D _ _).toModuleIso ≪≫ x')) := by
  subst hg'
  subst he'
  have hr : ∀ {k : Spec (CommRingCat.of C) ⟶ W} (hk : k = k),
      (pullbackCongr hk).app E = Iso.refl _ := fun _ => Iso.ext (by simp [pullbackCongr])
  rw [hr, Iso.refl_trans, affineTildePullbackTerm_mapIso,
    affineTildePullbackTerm_mapIso]
  exact iso_factor_cancel_aux (tilde.functor (CommRingCat.of D)) _ _ _ _ _ _ _
    (affineTildePullbackTerm_square g e hh h1 τ hτ)

/-- One-step factor identity: if the primed term identification over `B` is the
transported unprimed one followed by a module isomorphism `u`, then composing it with
`y'` is the pullback congruence, the transport of the unprimed identification
composed with `y`, and an explicit module isomorphism. -/
theorem affineTildePullbackTerm_factor_single {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {W : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ W)
    (g' : Spec (CommRingCat.of B) ⟶ W)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g = g')
    {E : W.Modules} {M : ModuleCat.{u} A} {M' : ModuleCat.{u} B}
    (e : (pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M)
    (e' : (pullback g').obj E ≅ (tilde.functor (CommRingCat.of B)).obj M')
    (u : ModuleCat.of B (B ⊗[A] M) ≅ M')
    (he' : e' = ((pullbackCongr hg'.symm).app E ≪≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso u)
    {Y : ModuleCat.{u} A} (y : M ≅ Y) {Y' : ModuleCat.{u} B} (y' : M' ≅ Y') :
    e' ≪≫ (tilde.functor (CommRingCat.of B)).mapIso y' =
    ((pullbackCongr hg').app E).symm ≪≫
      ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
          (e ≪≫ (tilde.functor (CommRingCat.of A)).mapIso y) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app Y ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        ((y.toLinearEquiv.baseChange A B _ _).toModuleIso.symm ≪≫ u ≪≫ y') := by
  subst hg'
  subst he'
  have hr : ∀ {k : Spec (CommRingCat.of B) ⟶ W} (hk : k = k),
      (pullbackCongr hk).app E = Iso.refl _ := fun _ => Iso.ext (by simp [pullbackCongr])
  rw [hr, affineTildePullbackTerm_mapIso]
  apply Iso.ext
  simp

end HodgeAtoms
