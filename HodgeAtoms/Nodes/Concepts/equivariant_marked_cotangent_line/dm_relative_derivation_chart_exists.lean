module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.Derivation.Basic
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_cartesian_chart_points
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_cartesian_point_extension
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_etale_thickening_lifts
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_etale_thickening_points
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_trivial_extension_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

universe u v

namespace HodgeAtoms.Stack

/-- In a 2-cartesian square, a derivation of the functions of an affine chart of `Y` over a chart
of `X` extends to a derivation of an affine étale chart of the fibre product which vanishes on the
functions of charts of the other factor. -/
@[blueprint "dm_relative_derivation_chart_exists"]
theorem dmChartDerivation_exists {X Y X' Y' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f) {A B R : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine R]
    (w : StackInGroupoids.Hom (schemeStack A) Y')
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (v : StackInGroupoids.Hom (schemeStack B) Y)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (φ : A ⟶ B)
    (α : Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v) (w.vcomp g)))
    (h : B ⟶ R) (c : StackInGroupoids.Hom (schemeStack R) X)
    (κ : Nonempty (@Iso ((schemeStack B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (v.vcomp p) ((HodgeAtoms.schemeStackMap h).vcomp c)))
    {M : Type v} [AddCommGroup M] [Module Γ(A, ⊤) M] (ν : Γ(B, ⊤) →+ M)
    (hν : ∀ b b' : Γ(B, ⊤), ν (b * b') = φ.appTop.hom b • ν b' + φ.appTop.hom b' • ν b)
    (hνR : ∀ s : Γ(R, ⊤), ν (h.appTop.hom s) = 0) :
    ∃ D : Derivation ℤ Γ(A, ⊤) M,
      (∀ b : Γ(B, ⊤), D (φ.appTop.hom b) = ν b) ∧
      ∀ {E : Scheme.{u}} [IsAffine E] (c' : StackInGroupoids.Hom (schemeStack E) X'),
        IsRepresentableWith (HoldsViaSome @Etale) c' → ∀ (χ : A ⟶ E),
        Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          ((HodgeAtoms.schemeStackMap χ).vcomp c') (w.vcomp p')) →
        ∀ e : Γ(E, ⊤), D (χ.appTop.hom e) = 0 := by
  obtain ⟨cell, hext⟩ := cart.exists_point_extension
  obtain ⟨α⟩ := α
  obtain ⟨κ⟩ := κ
  let A₀ : Type u := Γ(A, ⊤)
  let B₀ : Type u := Γ(B, ⊤)
  let R₀ : Type u := Γ(R, ⊤)
  let : Algebra B₀ A₀ := φ.appTop.hom.toAlgebra
  let : Algebra R₀ B₀ := h.appTop.hom.toAlgebra
  let dB : Derivation R₀ B₀ Ω[B₀⁄R₀] := KaehlerDifferential.D R₀ B₀
  -- it is enough to treat the universal coefficient module
  suffices huniv : ∃ D₀ : Derivation ℤ A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]),
      (∀ b : B₀, D₀ (φ.appTop.hom b) = (1 : A₀) ⊗ₜ[B₀] dB b) ∧
      ∀ {E : Scheme.{u}} [IsAffine E] (c' : StackInGroupoids.Hom (schemeStack E) X'),
        IsRepresentableWith (HoldsViaSome @Etale) c' → ∀ (χ : A ⟶ E),
        Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          ((HodgeAtoms.schemeStackMap χ).vcomp c') (w.vcomp p')) →
        ∀ e : Γ(E, ⊤), D₀ (χ.appTop.hom e) = 0 by
    obtain ⟨D₀, h₁, h₂⟩ := huniv
    let : Module B₀ M := Module.compHom M φ.appTop.hom
    let : IsScalarTower B₀ A₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let : Module R₀ M := Module.compHom M (φ.appTop.hom.comp h.appTop.hom)
    let : IsScalarTower R₀ B₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have h1 : ν 1 = 0 := by
      have h11 := hν 1 1
      rw [mul_one, _root_.map_one φ.appTop.hom, one_smul] at h11
      exact left_eq_add.1 h11
    let ν' : Derivation R₀ B₀ M :=
      { toFun := ν
        map_add' := fun a b => map_add ν a b
        map_smul' := fun r a => by
          change ν (h.appTop.hom r * a) = φ.appTop.hom (h.appTop.hom r) • ν a
          rw [hν, hνR, smul_zero, add_zero]
        map_one_eq_zero' := h1
        leibniz' := fun a b => hν a b }
    let l : (A₀ ⊗[B₀] Ω[B₀⁄R₀]) →ₗ[A₀] M := LinearMap.liftBaseChange A₀ ν'.liftKaehlerDifferential
    refine ⟨l.compDer D₀, fun b => ?_, ?_⟩
    · change l (D₀ (φ.appTop.hom b)) = ν b
      rw [h₁]
      change (1 : A₀) • ν'.liftKaehlerDifferential (dB b) = ν b
      rw [one_smul]
      exact ν'.liftKaehlerDifferential_comp_D b
    · intro E _ c' hc' χ δ e
      change l (D₀ (χ.appTop.hom e)) = 0
      rw [h₂ c' hc' χ δ e, map_zero]
  -- the square-zero extension
  let ι : A₀ →+* (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])) := TrivSqZeroExt.inlHom A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])
  let π : (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])) →+* A₀ := (TrivSqZeroExt.fstHom ℤ A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])).toRingHom
  have hπι : π.comp ι = RingHom.id A₀ := by ext a; rfl
  have htmul : ∀ (b : B₀) (m : Ω[B₀⁄R₀]),
      (1 : A₀) ⊗ₜ[B₀] (b • m) = (φ.appTop.hom b : A₀) • ((1 : A₀) ⊗ₜ[B₀] m) := by
    intro b m
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1
  let bmap : B₀ →+* (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])) :=
    { toFun := fun b => TrivSqZeroExt.inl (φ.appTop.hom b) +
        TrivSqZeroExt.inr ((1 : A₀) ⊗ₜ[B₀] dB b)
      map_one' := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [dB.map_one_eq_zero]
      map_mul' := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [dB.leibniz, TensorProduct.tmul_add, htmul, TrivSqZeroExt.snd_mul]
      map_zero' := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp
      map_add' := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [TensorProduct.tmul_add] }
  have hthick := HodgeAtoms.specMap_thickening_of_sq_zero (CommRingCat.ofHom π)
    (fun a => ⟨ι a, RingHom.congr_fun hπι a⟩) (fun x y hx hy => by
      change x.fst = 0 at hx
      change y.fst = 0 at hy
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hx]
      · simp [TrivSqZeroExt.snd_mul, hx, hy])
  have hjsurj : Surjective (Spec.map (CommRingCat.ofHom π)) := hthick.2
  let j : Spec (.of A₀) ⟶ Spec (.of (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]))) := Spec.map (CommRingCat.ofHom π)
  have : Surjective j := hthick.2
  let ρ : Spec (.of (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]))) ⟶ A := Spec.map (CommRingCat.ofHom ι) ≫ A.isoSpec.inv
  let xB : Spec (.of (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]))) ⟶ B := Spec.map (CommRingCat.ofHom bmap) ≫ B.isoSpec.inv
  have hjSpec : ∀ q : A₀ →+* (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])), π.comp q = RingHom.id A₀ →
      j ≫ Spec.map (CommRingCat.ofHom q) = 𝟙 _ := by
    intro q hq
    change Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom q) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hq]
    exact Spec.map_id _
  have hjρ : j ≫ ρ = A.isoSpec.inv :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ A.isoSpec.inv) (hjSpec ι hπι)).trans (Category.id_comp _))
  have hφinv : A.isoSpec.inv ≫ φ = Spec.map φ.appTop ≫ B.isoSpec.inv :=
    (Scheme.isoSpec_inv_naturality φ).symm
  have hjx : j ≫ xB = j ≫ ρ ≫ φ := by
    have h₁ : j ≫ Spec.map (CommRingCat.ofHom bmap) = Spec.map φ.appTop := by
      change Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom bmap) = _
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
      change (TrivSqZeroExt.inl (φ.appTop.hom b) +
        TrivSqZeroExt.inr ((1 : A₀) ⊗ₜ[B₀] dB b)).fst = φ.appTop.hom b
      simp
    rw [← Category.assoc j ρ φ, hjρ, hφinv]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ B.isoSpec.inv) h₁)
  have hxh : xB ≫ h = ρ ≫ φ ≫ h := by
    have h₁ : h.appTop ≫ CommRingCat.ofHom bmap =
        (h.appTop ≫ φ.appTop) ≫ CommRingCat.ofHom ι := by
      refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
      change TrivSqZeroExt.inl (φ.appTop.hom (h.appTop.hom s)) +
        TrivSqZeroExt.inr ((1 : A₀) ⊗ₜ[B₀] dB (h.appTop.hom s)) =
        TrivSqZeroExt.inl (φ.appTop.hom (h.appTop.hom s))
      have h0 : dB (h.appTop.hom s) = 0 := dB.map_algebraMap s
      rw [h0, TensorProduct.tmul_zero, TrivSqZeroExt.inr_zero, add_zero]
    have h₂ : ∀ q : B₀ →+* (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])), (Spec.map (CommRingCat.ofHom q) ≫ B.isoSpec.inv) ≫ h =
        Spec.map (h.appTop ≫ CommRingCat.ofHom q) ≫ R.isoSpec.inv := by
      intro q
      rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Spec.map_comp, Category.assoc]
    have h₃ : ρ ≫ φ ≫ h =
        Spec.map ((h.appTop ≫ φ.appTop) ≫ CommRingCat.ofHom ι) ≫ R.isoSpec.inv := by
      have h₄ : A.isoSpec.inv ≫ φ ≫ h = Spec.map (h.appTop ≫ φ.appTop) ≫ R.isoSpec.inv := by
        rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality h,
          ← Category.assoc (Spec.map φ.appTop), Scheme.isoSpec_inv_naturality φ, Category.assoc]
      change (Spec.map (CommRingCat.ofHom ι) ≫ A.isoSpec.inv) ≫ φ ≫ h = _
      rw [Category.assoc, h₄, Spec.map_comp (h.appTop ≫ φ.appTop), Category.assoc]
    exact (h₂ bmap).trans ((congrArg (fun m => Spec.map m ≫ R.isoSpec.inv) h₁).trans h₃.symm)
  -- points of the charts
  let o : ∀ (U : Scheme.{u}) {S : Scheme.{u}}, (S ⟶ U) →
      (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) := fun U S t =>
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op S)).symm t
  have hmap : ∀ {U V : Scheme.{u}} (χ : U ⟶ V) {S : Scheme.{u}} (t : S ⟶ U),
      ((HodgeAtoms.schemeStackMap χ).app (.mk (op S))).toFunctor.obj (o U t) = o V (t ≫ χ) := by
    intro U V χ S t
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op S)).injective
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map χ) (o U t)).trans ?_
    simp only [o, Equiv.apply_symm_apply]
    rfl
  have hres : ∀ {U : Scheme.{u}} {S S' : Scheme.{u}} (k : S' ⟶ S) (t : S ⟶ U),
      ((schemeStack U).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj (o U t) =
        o U (k ≫ t) := by
    intro U S S' k t
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op S')).injective
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj k.op.toLoc (o U t)).trans ?_
    simp only [o, Equiv.apply_symm_apply]
    rfl
  -- components of an isomorphism of morphisms of stacks
  let cmp : ∀ {H Z : SchPseudofunctor.{u}} {θ ω : H ⟶ Z}
      (_ : @Iso (H ⟶ Z) Pseudofunctor.StrongTrans.homCategory θ ω) (S : Scheme.{u})
      (t : H.obj (.mk (op S))),
      (θ.app (.mk (op S))).toFunctor.obj t ≅ (ω.app (.mk (op S))).toFunctor.obj t :=
    fun Γ S t => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op S)))).app t
  have hmod : ∀ {H Z : SchPseudofunctor.{u}} {θ ω : H ⟶ Z}
      (Γ : @Iso (H ⟶ Z) Pseudofunctor.StrongTrans.homCategory θ ω) {S S' : Scheme.{u}}
      (k : S' ⟶ S) (t : H.obj (.mk (op S))),
      (cmp Γ S' ((H.map k.op.toLoc).toFunctor.obj t)).hom ≫
          (ω.naturality k.op.toLoc).hom.toNatTrans.app t =
        (θ.naturality k.op.toLoc).hom.toNatTrans.app t ≫
          (Z.map k.op.toLoc).toFunctor.map (cmp Γ S t).hom := by
    intro H Z θ ω Γ S S' k t
    have hc : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : H.obj W),
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ W)).app x).hom =
          (Γ.hom.as.app W).toNatTrans.app x := by
      intro W x
      change (Pseudofunctor.StrongTrans.isoApp Γ W).hom.toNatTrans.app x = _
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
    dsimp only [cmp]
    rw [hc, hc]
    exact congrArg (fun τ => τ.toNatTrans.app t) (Γ.hom.as.naturality k.op.toLoc)
  have hsub : ∀ {U S : Scheme.{u}} (a b : (schemeStack U).toSchPseudofunctor.obj (.mk (op S))),
      Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun m m' => @Subsingleton.elim (a.down ⟶ b.down) inferInstance m m'⟩
  let ν' : ∀ {H Z : SchPseudofunctor.{u}} (θ : Pseudofunctor.StrongTrans H Z)
      {S S' : Scheme.{u}} (k : S' ⟶ S) (t : H.obj (.mk (op S))),
      (θ.app (.mk (op S'))).toFunctor.obj ((H.map k.op.toLoc).toFunctor.obj t) ≅
        (Z.map k.op.toLoc).toFunctor.obj ((θ.app (.mk (op S))).toFunctor.obj t) :=
    fun θ _ _ k t => (Cat.Hom.toNatIso (θ.naturality k.op.toLoc)).app t
  have hnat : ∀ {H Z : SchPseudofunctor.{u}} (θ : Pseudofunctor.StrongTrans H Z)
      {S S' : Scheme.{u}} (k : S' ⟶ S) {t t' : H.obj (.mk (op S))} (m : t ⟶ t'),
      (θ.app (.mk (op S'))).toFunctor.map ((H.map k.op.toLoc).toFunctor.map m) ≫
          (ν' θ k t').hom =
        (ν' θ k t).hom ≫
          (Z.map k.op.toLoc).toFunctor.map ((θ.app (.mk (op S))).toFunctor.map m) :=
    fun θ _ _ k _ _ m => (Cat.Hom.toNatIso (θ.naturality k.op.toLoc)).hom.naturality m
  have hcomp : ∀ {H K Z : SchPseudofunctor.{u}} (θ : Pseudofunctor.StrongTrans H K)
      (ω : Pseudofunctor.StrongTrans K Z) {S S' : Scheme.{u}} (k : S' ⟶ S)
      (t : H.obj (.mk (op S))),
      (ν' (θ.vcomp ω) k t).hom =
        (ω.app (.mk (op S'))).toFunctor.map (ν' θ k t).hom ≫
          (ν' ω k ((θ.app (.mk (op S))).toFunctor.obj t)).hom := by
    intro H K Z θ ω S S' k t
    change ((θ.toOplax.vcomp ω.toOplax).naturality k.op.toLoc).hom.toNatTrans.app t =
      (ω.app (.mk (op S'))).toFunctor.map ((θ.naturality k.op.toLoc).hom.toNatTrans.app t) ≫
        (ω.naturality k.op.toLoc).hom.toNatTrans.app ((θ.app (.mk (op S))).toFunctor.obj t)
    rw [Oplax.StrongTrans.vcomp_naturality_hom]
    change 𝟙 _ ≫
        (ω.app (.mk (op S'))).toFunctor.map ((θ.naturality k.op.toLoc).hom.toNatTrans.app t) ≫
        𝟙 _ ≫
        (ω.naturality k.op.toLoc).hom.toNatTrans.app ((θ.app (.mk (op S))).toFunctor.obj t) ≫
        𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hcmp : ∀ {H Z : SchPseudofunctor.{u}} {θ ω : H ⟶ Z}
      (Γ : @Iso (H ⟶ Z) Pseudofunctor.StrongTrans.homCategory θ ω) {S : Scheme.{u}}
      {t t' : H.obj (.mk (op S))} (m : t ⟶ t'),
      (θ.app (.mk (op S))).toFunctor.map m ≫ (cmp Γ S t').hom =
        (cmp Γ S t).hom ≫ (ω.app (.mk (op S))).toFunctor.map m :=
    fun Γ S _ _ m =>
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Γ (.mk (op S)))).hom.naturality m
  -- the points on the thickening
  let T' : Scheme.{u} := Spec (.of (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])))
  let xA := o A (S := T') ρ
  let yB := o B (S := T') xB
  let x₀ := ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj xA
  let zB := ((HodgeAtoms.schemeStackMap φ).app (.mk (op T'))).toFunctor.obj xA
  have hzB : zB = o B (ρ ≫ φ) := hmap φ ρ
  have hx₀ : x₀ = o A (j ≫ ρ) := hres j ρ
  have h₁ : ((HodgeAtoms.schemeStackMap φ).app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀ =
      ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj yB := by
    rw [hx₀, hres, hmap, Category.assoc, hjx]
  have hF : ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj yB =
      ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj zB := by
    rw [hzB, hres, hres, hjx]
  have hz : ((HodgeAtoms.schemeStackMap h).app (.mk (op T'))).toFunctor.obj yB =
      ((HodgeAtoms.schemeStackMap h).app (.mk (op T'))).toFunctor.obj zB := by
    rw [hzB, hmap, hmap]
    exact congrArg (o R) (hxh.trans (Category.assoc _ _ _).symm)
  let y₀ := (w.app (.mk (op T'))).toFunctor.obj xA
  let z₁ := (v.app (.mk (op T'))).toFunctor.obj yB
  let z₂ := (p'.app (.mk (op T'))).toFunctor.obj y₀
  let E₁ : ((HodgeAtoms.schemeStackMap h).vcomp c |>.app (.mk (op T'))).toFunctor.obj yB ≅
      ((HodgeAtoms.schemeStackMap h).vcomp c |>.app (.mk (op T'))).toFunctor.obj zB :=
    eqToIso (congrArg (c.app (.mk (op T'))).toFunctor.obj hz)
  let γ : (p.app (.mk (op T'))).toFunctor.obj z₁ ≅ (f.app (.mk (op T'))).toFunctor.obj z₂ :=
    cmp κ T' yB ≪≫ E₁ ≪≫ (cmp κ T' zB).symm ≪≫
      (p.app (.mk (op T'))).toFunctor.mapIso (cmp α T' xA) ≪≫ cmp cell T' y₀
  let a₀ : (g.app (.mk (op (Spec (.of A₀))))).toFunctor.obj
        ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀) ≅
      (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z₁ :=
    (cmp α _ x₀).symm ≪≫ (v.app _).toFunctor.mapIso (eqToIso h₁) ≪≫
      (Cat.Hom.toNatIso (v.naturality j.op.toLoc)).app yB
  let b₀ : (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.obj
        ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀) ≅
      (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z₂ :=
    (Cat.Hom.toNatIso ((w.vcomp p').naturality j.op.toLoc)).app xA
  have hcompat : (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map a₀.hom ≫
        (p.naturality j.op.toLoc).hom.toNatTrans.app z₁ ≫
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom =
      (cell.hom.as.app (.mk (op (Spec (.of A₀))))).toNatTrans.app
          ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀) ≫
        (f.app (.mk (op (Spec (.of A₀))))).toFunctor.map b₀.hom ≫
        (f.naturality j.op.toLoc).hom.toNatTrans.app z₂ := by
    have h₁' : ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj yB =
        ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj zB := hF
    let m₁ := eqToHom h₁'
    let α₀ := cmp α (Spec (.of A₀)) x₀
    let αx := cmp α T' xA
    let ws := (ν' w j xA).hom
    let C₀ := (cmp cell (Spec (.of A₀))
      ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀)).hom
    -- composites of the maps of the square
    have key : ∀ {D : Type (u + 1)} [Category.{u} D] {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ : D}
        {Q₁ Q₂ Q₃ : D}
        (f₁ : P₀ ⟶ P₁) (f₂ : P₁ ⟶ P₂) (f₃ : P₂ ⟶ P₃) (pn : P₃ ⟶ P₄) (K : P₄ ⟶ P₅)
        (G : P₅ ⟶ P₆) (Hc : P₆ ⟶ P₇) (m₁' : P₂ ⟶ Q₁) (N : Q₁ ⟶ P₅) (pvz : Q₁ ⟶ Q₂)
        (pnz : Q₂ ⟶ P₅) (pYα : Q₂ ⟶ Q₃) (pnw : Q₃ ⟶ P₆) (pgwn : P₀ ⟶ P₈)
        (pgn : P₈ ⟶ Q₃) (GP : P₈ ⟶ P₆) (C₁ : P₈ ⟶ P₉) (FP : P₉ ⟶ P₇)
        {R₁ R₂ : D} (C₀' : P₀ ⟶ R₁) (fpwn : R₁ ⟶ P₉) (fpn : P₉ ⟶ R₂) (fn : R₂ ⟶ P₇)
        (fb : R₁ ⟶ R₂),
        f₃ ≫ pn ≫ K = m₁' ≫ N → N = pvz ≫ pnz → pnz ≫ G = pYα ≫ pnw →
        f₁ ≫ f₂ ≫ m₁' ≫ pvz ≫ pYα = pgwn ≫ pgn → pgn ≫ pnw = GP → GP ≫ Hc = C₁ ≫ FP →
        pgwn ≫ C₁ = C₀' ≫ fpwn → FP = fpn ≫ fn → fpwn ≫ fpn = fb →
        (f₁ ≫ f₂ ≫ f₃) ≫ pn ≫ K ≫ G ≫ Hc = C₀' ≫ fb ≫ fn := by
      intro D _ P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ Q₁ Q₂ Q₃ f₁ f₂ f₃ pn K G Hc m₁' N pvz pnz pYα
        pnw pgwn pgn GP C₁ FP R₁ R₂ C₀' fpwn fpn fn fb e1 e2 e3 e4 e5 e6 e7 e8 e9
      rw [Category.assoc, Category.assoc, reassoc_of% e1, e2, Category.assoc, reassoc_of% e3,
        reassoc_of% e4, reassoc_of% e5, e6, reassoc_of% e7, e8, reassoc_of% e9]
    have hY : α₀.inv ≫ (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom h₁) ≫
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map m₁ ≫ (ν' v j zB).hom ≫
          (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map αx.hom =
        (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map ws ≫ (ν' g j y₀).hom := by
      let s := HodgeAtoms.schemeStackMap φ
      let n := ν' s j xA
      have e1 : (ν' v j zB).hom = (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv ≫
          (ν' (s.vcomp v) j xA).hom := by
        erw [hcomp s v j xA, ← Functor.map_comp_assoc, n.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have e2 : (ν' (s.vcomp v) j xA).hom ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map αx.hom =
          α₀.hom ≫ (ν' (w.vcomp g) j xA).hom := (hmod α j xA).symm
      have e3 : (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom h₁) ≫
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map m₁ ≫
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv = 𝟙 _ := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        refine Eq.trans (congrArg (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map
          (@Subsingleton.elim _ (hsub _ _) _ (𝟙 _))) ?_
        exact CategoryTheory.Functor.map_id _ _
      erw [e1, Category.assoc, e2]
      refine (congrArg (fun m => α₀.inv ≫ m) ?_).trans
        ((α₀.inv_hom_id_assoc _).trans (hcomp w g j xA))
      erw [← Category.assoc, ← Category.assoc]
      refine (congrArg (fun m => m ≫ α₀.hom ≫ (ν' (w.vcomp g) j xA).hom) ?_).trans
        (Category.id_comp _)
      exact (Category.assoc _ _ _).trans e3
    have hinv : ∀ t : (schemeStack B).toSchPseudofunctor.obj (.mk (op T')),
        (cmp κ.symm T' t).inv = (cmp κ T' t).hom ∧ (cmp κ.symm T' t).hom = (cmp κ T' t).inv := by
      intro t
      constructor
      · change (Pseudofunctor.StrongTrans.isoApp κ.symm _).inv.toNatTrans.app t =
          (Pseudofunctor.StrongTrans.isoApp κ _).hom.toNatTrans.app t
        rw [Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
      · change (Pseudofunctor.StrongTrans.isoApp κ.symm _).hom.toNatTrans.app t =
          (Pseudofunctor.StrongTrans.isoApp κ _).inv.toNatTrans.app t
        rw [Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
        rfl
    have hK := map_comparison_of_eq (HodgeAtoms.schemeStackMap h) c (v.vcomp p) κ.symm j yB zB
      hz hF (fun _ _ => hsub _ _)
    rw [(hinv yB).1, (hinv zB).2] at hK
    have hmapγ : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom =
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((cmp κ T' yB).hom ≫ E₁.hom ≫ (cmp κ T' zB).inv) ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((p.app (.mk (op T'))).toFunctor.map αx.hom) ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp cell T' y₀).hom := by
      erw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg _ ?_
      simp only [Category.assoc]
      rfl
    have ha₀ : (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map a₀.hom =
        (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map α₀.inv ≫
          (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map
            ((v.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom h₁)) ≫
          (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' v j yB).hom := by
      erw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    have hC₀ : (cell.hom.as.app (.mk (op (Spec (.of A₀))))).toNatTrans.app
        ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.obj x₀) = C₀ := by
      dsimp only [C₀, cmp]
      change _ = (Pseudofunctor.StrongTrans.isoApp cell _).hom.toNatTrans.app _
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
    rw [ha₀, hmapγ, hC₀]
    refine key _ _ _ _ _ _ _
      ((p.app (.mk (op (Spec (.of A₀))))).toFunctor.map
        ((v.app (.mk (op (Spec (.of A₀))))).toFunctor.map m₁))
      (ν' (v.vcomp p) j zB).hom
      ((p.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' v j zB).hom)
      (ν' p j ((v.app (.mk (op T'))).toFunctor.obj zB)).hom
      ((p.app (.mk (op (Spec (.of A₀))))).toFunctor.map
        ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map αx.hom))
      (ν' p j ((g.app (.mk (op T'))).toFunctor.obj y₀)).hom
      ((p.app (.mk (op (Spec (.of A₀))))).toFunctor.map
        ((g.app (.mk (op (Spec (.of A₀))))).toFunctor.map ws))
      ((p.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' g j y₀).hom)
      (ν' (g.vcomp p) j y₀).hom
      (cmp cell (Spec (.of A₀))
        ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y₀)).hom
      (ν' (p'.vcomp f) j y₀).hom C₀
      ((f.app (.mk (op (Spec (.of A₀))))).toFunctor.map
        ((p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map ws))
      ((f.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' p' j y₀).hom)
      (ν' f j ((p'.app (.mk (op T'))).toFunctor.obj y₀)).hom
      ((f.app (.mk (op (Spec (.of A₀))))).toFunctor.map b₀.hom)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h3 : (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' v j yB).hom ≫
          (ν' p j z₁).hom = (ν' (v.vcomp p) j yB).hom := (hcomp v p j yB).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg₂ (· ≫ ·) h3 hK).trans ?_
      refine ((ν' (v.vcomp p) j yB).hom_inv_id_assoc _).trans ?_
      refine congrArg (fun m => m ≫ (ν' (v.vcomp p) j zB).hom) ?_
      exact (eqToHom_map ((p.app (.mk (op (Spec (.of A₀))))).toFunctor)
        (congrArg (v.app (.mk (op (Spec (.of A₀))))).toFunctor.obj h₁')).symm.trans
        (congrArg (p.app (.mk (op (Spec (.of A₀))))).toFunctor.map
          (eqToHom_map (v.app (.mk (op (Spec (.of A₀))))).toFunctor h₁').symm)
    · exact hcomp v p j zB
    · exact (hnat p j αx.hom).symm
    · repeat erw [← Functor.map_comp]
      exact congrArg _ hY
    · exact (hcomp g p j y₀).symm
    · exact (hmod cell j y₀).symm
    · rw [← Functor.comp_map]
      exact (hcmp cell ws)
    · exact hcomp p' f j y₀
    · erw [← Functor.map_comp]
      refine congrArg _ ?_
      exact (hcomp w p' j xA).symm
  obtain ⟨y, a, b, τ, hτg, hτp⟩ := hext j z₁ z₂ γ _ a₀ b₀ hcompat
  obtain ⟨x, hx, β, hβ⟩ := etaleStackPoint_exists_lift w hw j hthick.1 x₀ y τ
  let r : T' ⟶ A := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T') x
  have hxr : x = o A r := (Equiv.symm_apply_apply _ _).symm
  have hjr : j ≫ r = A.isoSpec.inv := by
    have h := congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A)
      (op (Spec (.of A₀)))) hx
    rw [hxr, hres, hx₀] at h
    simp only [o, Equiv.apply_symm_apply] at h
    exact h.trans hjρ
  have hrφ : r ≫ φ = xB := by
    have hu : j ≫ r ≫ φ = j ≫ xB := by
      rw [← Category.assoc, hjr, hjx, ← Category.assoc j ρ φ, hjρ]
    have h₂ : o B (r ≫ φ) =
        ((HodgeAtoms.schemeStackMap φ).app (.mk (op T'))).toFunctor.obj x := by
      rw [hxr, hmap]
    have hF' : ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (o B (r ≫ φ)) =
        ((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj yB := by
      rw [hres, hres, hu]
    let η : (v.app (.mk (op T'))).toFunctor.obj (o B (r ≫ φ)) ≅ z₁ :=
      (v.app _).toFunctor.mapIso (eqToIso h₂) ≪≫ cmp α T' x ≪≫
        (g.app _).toFunctor.mapIso β ≪≫ a
    have hη : (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.hom =
        (v.naturality j.op.toLoc).inv.toNatTrans.app (o B (r ≫ φ)) ≫
          eqToHom (congrArg (v.app (.mk (op (Spec (.of A₀))))).toFunctor.obj hF') ≫
          (v.naturality j.op.toLoc).hom.toNatTrans.app yB := by
      let s := HodgeAtoms.schemeStackMap φ
      let n := ν' s j x
      let e₂ := eqToHom h₂
      have h1 : (ν' v j (o B (r ≫ φ))).hom ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((v.app (.mk (op T'))).toFunctor.map e₂) =
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₂) ≫
            (ν' v j ((s.app (.mk (op T'))).toFunctor.obj x)).hom :=
        (hnat v j e₂).symm
      have h2 : (ν' v j ((s.app (.mk (op T'))).toFunctor.obj x)).hom =
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv ≫ (ν' (s.vcomp v) j x).hom := by
        erw [hcomp s v j x, ← Functor.map_comp_assoc, n.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have h3 : (ν' (s.vcomp v) j x).hom ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp α T' x).hom =
          (cmp α (Spec (.of A₀))
              (((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x)).hom ≫
            (ν' (w.vcomp g) j x).hom := (hmod α j x).symm
      have h4 := hcomp w g j x
      have h5 : (ν' g j ((w.app (.mk (op T'))).toFunctor.obj x)).hom ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((g.app (.mk (op T'))).toFunctor.map β.hom) =
          (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom) ≫
            (ν' g j y).hom := (hnat g j β.hom).symm
      have h6 : (ν' w j x).hom ≫ (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom =
          (w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx) ≫ τ.hom := by
        rw [eqToHom_map]
        exact (Iso.eq_inv_comp (ν' w j x)).1 hβ
      have h6' : (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' w j x).hom ≫
            (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom) =
          (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map τ.hom := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ h6
      have h7 : (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map τ.hom ≫ (ν' g j y).hom ≫
          (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.hom = a₀.hom := by
        refine (congrArg (fun m => m ≫ _ ≫ _) hτg).trans ?_
        simp only [Category.assoc]
        refine (congrArg (fun m => a₀.hom ≫ _ ≫ m)
          ((ν' g j y).inv_hom_id_assoc _)).trans ?_
        rw [← Functor.map_comp, a.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have h9 : (cmp α (Spec (.of A₀))
              (((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x)).hom ≫
            (g.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (cmp α (Spec (.of A₀)) x₀).inv =
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map
            ((s.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) := by
        erw [← Category.assoc, Iso.comp_inv_eq]
        exact (hcmp α (eqToHom hx)).symm
      have key : ∀ {D : Type (u + 1)} [Category.{u} D] {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ : D}
          {Q₁ Q₂ Q₃ Q₄ Z₁ : D}
          (n1 : P₁ ⟶ Q₁) (f1 : Q₁ ⟶ Q₂) (f2 : Q₂ ⟶ Q₃) (f3 : Q₃ ⟶ Q₄) (f4 : Q₄ ⟶ Z₁)
          (b₁ : P₁ ⟶ P₂) (n1' : P₂ ⟶ Q₂) (c₁ : P₂ ⟶ P₃) (N : P₃ ⟶ Q₂) (α1 : P₃ ⟶ P₄)
          (M : P₄ ⟶ Q₃) (gw : P₄ ⟶ P₅) (gn : P₅ ⟶ Q₃) (gβ : P₅ ⟶ P₆) (gny : P₆ ⟶ Q₄)
          (ge : P₄ ⟶ P₇) (gτ : P₇ ⟶ P₆) (a0 : P₇ ⟶ Z₁) (αi : P₇ ⟶ P₈) (vh : P₈ ⟶ P₉)
          (n2 : P₉ ⟶ Z₁) (se : P₃ ⟶ P₈) (mid : P₁ ⟶ P₉),
          n1 ≫ f1 = b₁ ≫ n1' → n1' = c₁ ≫ N → N ≫ f2 = α1 ≫ M → M = gw ≫ gn →
          gn ≫ f3 = gβ ≫ gny → gw ≫ gβ = ge ≫ gτ → gτ ≫ gny ≫ f4 = a0 →
          a0 = αi ≫ vh ≫ n2 → α1 ≫ ge ≫ αi = se → b₁ ≫ c₁ ≫ se ≫ vh = mid →
          n1 ≫ f1 ≫ f2 ≫ f3 ≫ f4 = mid ≫ n2 := by
        intro D _ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ Q₁ Q₂ Q₃ Q₄ Z₁ n1 f1 f2 f3 f4 b₁ n1' c₁ N α1 M gw gn
          gβ gny ge gτ a0 αi vh n2 se mid e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
        rw [reassoc_of% e1, e2, Category.assoc, reassoc_of% e3, e4, Category.assoc,
          reassoc_of% e5, reassoc_of% e6, e7, e8, reassoc_of% e9, reassoc_of% e10]
      have h10 : (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack B).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₂) ≫
            (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv ≫
            (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((s.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom h₁) =
          (v.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hF') := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (@Subsingleton.elim _ (hsub _ _) _ _)
      have hη₀ : (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.hom =
          (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((v.app (.mk (op T'))).toFunctor.map e₂) ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp α T' x).hom ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((g.app (.mk (op T'))).toFunctor.map β.hom) ≫
            (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.hom := by
        erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg _ ?_
        rfl
      refine (Iso.eq_inv_comp (ν' v j (o B (r ≫ φ)))).2 ?_
      rw [hη₀, ← eqToHom_map (v.app (.mk (op (Spec (.of A₀))))).toFunctor hF']
      exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
        h6' h7 rfl h9 h10
    obtain ⟨e, -⟩ := etaleStackPoints_eq_of_surjective v hv j (r ≫ φ) xB hu η hF' hη
    exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) (op T')).symm.injective e
  have hrχ : ∀ {E : Scheme.{u}} [IsAffine E] (c' : StackInGroupoids.Hom (schemeStack E) X'),
      IsRepresentableWith (HoldsViaSome @Etale) c' → ∀ (χ : A ⟶ E),
      Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((HodgeAtoms.schemeStackMap χ).vcomp c') (w.vcomp p')) → r ≫ χ = ρ ≫ χ := by
    intro E _ c' hc' χ δ
    obtain ⟨δ⟩ := δ
    have hu : j ≫ r ≫ χ = j ≫ ρ ≫ χ := by
      rw [← Category.assoc, hjr, ← Category.assoc j ρ χ, hjρ]
    have h₂ : o E (r ≫ χ) =
        ((HodgeAtoms.schemeStackMap χ).app (.mk (op T'))).toFunctor.obj x := by
      rw [hxr, hmap]
    have h₃ : ((HodgeAtoms.schemeStackMap χ).app (.mk (op T'))).toFunctor.obj xA =
        o E (ρ ≫ χ) := hmap χ ρ
    have hF' : ((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (o E (r ≫ χ)) =
        ((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (o E (ρ ≫ χ)) := by
      rw [hres, hres, hu]
    let η : (c'.app (.mk (op T'))).toFunctor.obj (o E (r ≫ χ)) ≅
        (c'.app (.mk (op T'))).toFunctor.obj (o E (ρ ≫ χ)) :=
      (c'.app _).toFunctor.mapIso (eqToIso h₂) ≪≫ cmp δ T' x ≪≫
        (p'.app _).toFunctor.mapIso β ≪≫ b ≪≫ (cmp δ T' xA).symm ≪≫
        (c'.app _).toFunctor.mapIso (eqToIso h₃)
    have hη : (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.hom =
        (c'.naturality j.op.toLoc).inv.toNatTrans.app (o E (r ≫ χ)) ≫
          eqToHom (congrArg (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.obj hF') ≫
          (c'.naturality j.op.toLoc).hom.toNatTrans.app (o E (ρ ≫ χ)) := by
      let s := HodgeAtoms.schemeStackMap χ
      let n := ν' s j x
      let e₂ := eqToHom h₂
      let e₃ := eqToHom h₃
      have h1 : (ν' c' j (o E (r ≫ χ))).hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((c'.app (.mk (op T'))).toFunctor.map e₂) =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₂) ≫
            (ν' c' j ((s.app (.mk (op T'))).toFunctor.obj x)).hom :=
        (hnat c' j e₂).symm
      have h2 : (ν' c' j ((s.app (.mk (op T'))).toFunctor.obj x)).hom =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv ≫
            (ν' (s.vcomp c') j x).hom := by
        erw [hcomp s c' j x, ← Functor.map_comp_assoc, n.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have h3 : (ν' (s.vcomp c') j x).hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp δ T' x).hom =
          (cmp δ (Spec (.of A₀))
              (((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x)).hom ≫
            (ν' (w.vcomp p') j x).hom := (hmod δ j x).symm
      have h4 := hcomp w p' j x
      have h5 : (ν' p' j ((w.app (.mk (op T'))).toFunctor.obj x)).hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((p'.app (.mk (op T'))).toFunctor.map β.hom) =
          (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom) ≫
            (ν' p' j y).hom := (hnat p' j β.hom).symm
      have h6 : (ν' w j x).hom ≫ (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom =
          (w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx) ≫ τ.hom := by
        rw [eqToHom_map]
        exact (Iso.eq_inv_comp (ν' w j x)).1 hβ
      have h6' : (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' w j x).hom ≫
            (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β.hom) =
          (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map τ.hom := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ h6
      have h7 : (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map τ.hom ≫ (ν' p' j y).hom ≫
          (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.hom = b₀.hom := by
        refine (congrArg (fun m => m ≫ _ ≫ _) hτp).trans ?_
        simp only [Category.assoc]
        refine (congrArg (fun m => b₀.hom ≫ _ ≫ m)
          ((ν' p' j y).inv_hom_id_assoc _)).trans ?_
        rw [← Functor.map_comp, b.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have h8 : b₀.hom ≫ (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp δ T' xA).inv =
          (cmp δ (Spec (.of A₀)) x₀).inv ≫ (ν' (s.vcomp c') j xA).hom := by
        refine (Iso.eq_inv_comp (cmp δ (Spec (.of A₀)) x₀)).2 ?_
        have h := hmod δ j xA
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (fun m => m ≫ _) h).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        erw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      have h9 : (cmp δ (Spec (.of A₀))
              (((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x)).hom ≫
            (p'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((w.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (cmp δ (Spec (.of A₀)) x₀).inv =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
            ((s.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) := by
        erw [← Category.assoc, Iso.comp_inv_eq]
        exact (hcmp δ (eqToHom hx)).symm
      have h11 : (ν' (s.vcomp c') j xA).hom =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' s j xA).hom ≫
            (ν' c' j ((s.app (.mk (op T'))).toFunctor.obj xA)).hom := hcomp s c' j xA
      have h12 : (ν' c' j ((s.app (.mk (op T'))).toFunctor.obj xA)).hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((c'.app (.mk (op T'))).toFunctor.map e₃) =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₃) ≫
            (ν' c' j (o E (ρ ≫ χ))).hom :=
        (hnat c' j e₃).symm
      have h10 : (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₂) ≫
            (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map n.inv ≫
            (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              ((s.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hx)) ≫
            (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map (ν' s j xA).hom ≫
            (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map
              (((schemeStack E).toSchPseudofunctor.map j.op.toLoc).toFunctor.map e₃) =
          (c'.app (.mk (op (Spec (.of A₀))))).toFunctor.map (eqToHom hF') := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (@Subsingleton.elim _ (hsub _ _) _ _)
      have key : ∀ {D : Type (u + 1)} [Category.{u} D]
          {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ : D} {Q₁ Q₂ Q₃ Q₄ Z₁ Z₂ Z₃ : D}
          (n1 : P₁ ⟶ Q₁) (f1 : Q₁ ⟶ Q₂) (f2 : Q₂ ⟶ Q₃) (f3 : Q₃ ⟶ Q₄) (f4 : Q₄ ⟶ Z₁)
          (f5 : Z₁ ⟶ Z₂) (f6 : Z₂ ⟶ Z₃)
          (b₁ : P₁ ⟶ P₂) (n1' : P₂ ⟶ Q₂) (c₁ : P₂ ⟶ P₃) (N : P₃ ⟶ Q₂) (α1 : P₃ ⟶ P₄)
          (M : P₄ ⟶ Q₃) (gw : P₄ ⟶ P₅) (gn : P₅ ⟶ Q₃) (gβ : P₅ ⟶ P₆) (gny : P₆ ⟶ Q₄)
          (ge : P₄ ⟶ P₇) (gτ : P₇ ⟶ P₆) (b0 : P₇ ⟶ Z₁) (αi : P₇ ⟶ P₈) (N' : P₈ ⟶ Z₂)
          (cs : P₈ ⟶ P₉) (nz : P₉ ⟶ Z₂) (e3' : P₉ ⟶ P₁₀) (n2 : P₁₀ ⟶ Z₃) (se : P₃ ⟶ P₈)
          (mid : P₁ ⟶ P₁₀),
          n1 ≫ f1 = b₁ ≫ n1' → n1' = c₁ ≫ N → N ≫ f2 = α1 ≫ M → M = gw ≫ gn →
          gn ≫ f3 = gβ ≫ gny → gw ≫ gβ = ge ≫ gτ → gτ ≫ gny ≫ f4 = b0 →
          b0 ≫ f5 = αi ≫ N' → α1 ≫ ge ≫ αi = se → N' = cs ≫ nz → nz ≫ f6 = e3' ≫ n2 →
          b₁ ≫ c₁ ≫ se ≫ cs ≫ e3' = mid →
          n1 ≫ f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 = mid ≫ n2 := by
        intro D _ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ Q₁ Q₂ Q₃ Q₄ Z₁ Z₂ Z₃ n1 f1 f2 f3 f4 f5 f6 b₁
          n1' c₁ N α1 M gw gn gβ gny ge gτ b0 αi N' cs nz e3' n2 se mid e1 e2 e3 e4 e5 e6 e7 e8
          e9 e10 e11 e12
        rw [reassoc_of% e1, e2, Category.assoc, reassoc_of% e3, e4, Category.assoc,
          reassoc_of% e5, reassoc_of% e6, reassoc_of% e7, reassoc_of% e8, reassoc_of% e9, e10,
          Category.assoc, e11, reassoc_of% e12]
      have hη₀ : (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map η.hom =
          (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((c'.app (.mk (op T'))).toFunctor.map e₂) ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp δ T' x).hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((p'.app (.mk (op T'))).toFunctor.map β.hom) ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.hom ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cmp δ T' xA).inv ≫
            (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
              ((c'.app (.mk (op T'))).toFunctor.map e₃) := by
        erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_comp]
        refine congrArg _ ?_
        rfl
      refine (Iso.eq_inv_comp (ν' c' j (o E (r ≫ χ)))).2 ?_
      rw [hη₀, ← eqToHom_map (c'.app (.mk (op (Spec (.of A₀))))).toFunctor hF']
      exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        h1 h2 h3 h4 h5 h6' h7 h8 h9 h11 h12 h10
    obtain ⟨e, -⟩ := etaleStackPoints_eq_of_surjective c' hc' j (r ≫ χ) (ρ ≫ χ) hu η hF' hη
    exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj E) (op T')).symm.injective e
  -- the retraction of the thickening gives the derivation
  let rm : CommRingCat.of A₀ ⟶ CommRingCat.of (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀])) := Spec.preimage (r ≫ A.isoSpec.hom)
  have hrm : r = Spec.map rm ≫ A.isoSpec.inv := by
    simp only [rm, Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hfst : π.comp rm.hom = RingHom.id A₀ := by
    have h : Spec.map (rm ≫ CommRingCat.ofHom π) = Spec.map (𝟙 (CommRingCat.of A₀)) := by
      rw [Spec.map_comp, Spec.map_id]
      apply (cancel_mono A.isoSpec.inv).1
      rw [Category.assoc, ← hrm, Category.id_comp]
      exact hjr
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hfst' : ∀ c : A₀, (rm.hom c).fst = c := fun c => RingHom.congr_fun hfst c
  let D₀ : Derivation ℤ A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]) :=
    Derivation.mk'
      (AddMonoidHom.toIntLinearMap
        { toFun := fun c => (rm.hom c).snd
          map_zero' := by rw [map_zero, TrivSqZeroExt.snd_zero]
          map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add] })
      (fun a b => by
        change (rm.hom (a * b)).snd = a • (rm.hom b).snd + b • (rm.hom a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst', hfst', op_smul_eq_smul])
  have hpull : ∀ {F : Scheme.{u}} [IsAffine F] (χ : A ⟶ F) (q : Γ(F, ⊤) →+* (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]))),
      r ≫ χ = Spec.map (CommRingCat.ofHom q) ≫ F.isoSpec.inv →
      ∀ e : Γ(F, ⊤), rm.hom (χ.appTop.hom e) = q e := by
    intro F _ χ q hq e
    have h : χ.appTop ≫ rm = CommRingCat.ofHom q := by
      apply Spec.map_injective
      apply (cancel_mono F.isoSpec.inv).1
      rw [← hq, Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality, ← Category.assoc,
        ← hrm]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) e
  refine ⟨D₀, fun e => ?_, fun {E} _ c' hc' χ δ e => ?_⟩
  · change (rm.hom (φ.appTop.hom e)).snd = _
    rw [hpull φ bmap hrφ e]
    change (TrivSqZeroExt.inl (φ.appTop.hom e) +
      TrivSqZeroExt.inr ((1 : A₀) ⊗ₜ[B₀] dB e) : (TrivSqZeroExt A₀ (A₀ ⊗[B₀] Ω[B₀⁄R₀]))).snd = _
    simp
  · change (rm.hom (χ.appTop.hom e)).snd = 0
    have h : r ≫ χ = Spec.map (CommRingCat.ofHom (ι.comp χ.appTop.hom)) ≫ E.isoSpec.inv := by
      rw [hrχ c' hc' χ δ]
      change (Spec.map (CommRingCat.ofHom ι) ≫ A.isoSpec.inv) ≫ χ = _
      rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, CommRingCat.ofHom_comp,
        Spec.map_comp, Category.assoc]
      rfl
    rw [hpull χ _ h e]
    exact TrivSqZeroExt.snd_inl _ _

end HodgeAtoms.Stack
