module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.natural_ring_auto_eq_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.spec_auto_eq_id_of_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scheme_auto_eq_id_of_affineOpens
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u v w

/-- Any natural automorphism of the forgetful functor from the CoGrothendieck total category of
a `Cat`-valued pseudofunctor on schemes is the identity on every object. -/
theorem forget_auto_trivial
    (D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})
    (a : Pseudofunctor.CoGrothendieck.forget D ≅ Pseudofunctor.CoGrothendieck.forget D)
    (z : Pseudofunctor.CoGrothendieck D) :
    a.hom.app z = 𝟙 z.base := by
  let zPull : ∀ {V : Scheme.{u}}, (V ⟶ z.base) → Pseudofunctor.CoGrothendieck D :=
    fun {V} h => ⟨V, (D.map h.op.toLoc).toFunctor.obj z.fiber⟩
  let g : ∀ {V : Scheme.{u}} (h : V ⟶ z.base), V ≅ V :=
    fun h => a.app (zPull h)
  have hg_nat : ∀ {V W : Scheme.{u}} (h : V ⟶ z.base) (k : W ⟶ V),
      k ≫ (g h).hom = (g (k ≫ h)).hom ≫ k := by
    intro V W h k
    have heq : (k ≫ h).op.toLoc = h.op.toLoc ≫ k.op.toLoc := by
      rw [op_comp, Quiver.Hom.comp_toLoc]
    let u : zPull (k ≫ h) ⟶ zPull h :=
      ⟨k,
        eqToHom (congrArg (fun f => (D.map f).toFunctor.obj z.fiber) heq) ≫
        (D.mapComp h.op.toLoc k.op.toLoc).hom.toNatTrans.app z.fiber ≫
        eqToHom (congrArg (fun F => F.obj z.fiber)
          (Cat.Hom.comp_toFunctor (D.map h.op.toLoc) (D.map k.op.toLoc)))⟩
    exact a.hom.naturality u
  have hg_base : ∀ {V : Scheme.{u}} (h : V ⟶ z.base),
      h ≫ a.hom.app z = (g h).hom ≫ h := by
    intro V h
    let u : zPull h ⟶ z := ⟨h, 𝟙 _⟩
    exact a.hom.naturality u
  have hSpec : ∀ (A : CommRingCat.{u}) (h : Spec A ⟶ z.base), (g h).hom = 𝟙 (Spec A) := by
    intro A h
    let eOf : ∀ {B : CommRingCat.{u}} (i : A ⟶ B), B ≅ B := fun {B} i =>
      let hi : Spec B ⟶ z.base := Spec.map i ≫ h
      { hom := (Scheme.ΓSpecIso B).inv ≫ (g hi).hom.appTop ≫ (Scheme.ΓSpecIso B).hom
        inv := (Scheme.ΓSpecIso B).inv ≫ (g hi).inv.appTop ≫ (Scheme.ΓSpecIso B).hom
        hom_inv_id := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (g hi).hom.appTop, ← Scheme.Hom.comp_appTop,
            Iso.inv_hom_id]
          simp
        inv_hom_id := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (g hi).inv.appTop, ← Scheme.Hom.comp_appTop,
            Iso.hom_inv_id]
          simp }
    let b : ∀ {B : Type u} [CommRing B], (A →+* B) → (B ≃+* B) := fun {B} _ i =>
      (eOf (B := CommRingCat.of B) (CommRingCat.ofHom i)).commRingCatIsoToRingEquiv
    have hb_nat : ∀ {B C : Type u} [CommRing B] [CommRing C]
        (i : A →+* B) (j : A →+* C) (f : B →+* C),
        f.comp i = j → ∀ x : B, f (b i x) = b j (f x) := by
      intro B C _ _ i j f hcomp x
      let B' : CommRingCat.{u} := CommRingCat.of B
      let C' : CommRingCat.{u} := CommRingCat.of C
      let i' : A ⟶ B' := CommRingCat.ofHom i
      let j' : A ⟶ C' := CommRingCat.ofHom j
      let f' : B' ⟶ C' := CommRingCat.ofHom f
      have hif : i' ≫ f' = j' := by
        apply ConcreteCategory.ext
        apply RingHom.ext
        intro a
        exact congrArg (fun φ => φ a) hcomp
      have hspec_comp : Spec.map f' ≫ (Spec.map i' ≫ h) = Spec.map j' ≫ h := by
        rw [← Category.assoc, ← Spec.map_comp, hif]
      have hsch : Spec.map f' ≫ (g (Spec.map i' ≫ h)).hom =
          (g (Spec.map j' ≫ h)).hom ≫ Spec.map f' := by
        simpa [hspec_comp] using hg_nat (Spec.map i' ≫ h) (Spec.map f')
      have happ : (g (Spec.map i' ≫ h)).hom.appTop ≫ (Spec.map f').appTop =
          (Spec.map f').appTop ≫ (g (Spec.map j' ≫ h)).hom.appTop := by
        simpa [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop hsch
      have hring : (eOf i').hom ≫ f' = f' ≫ (eOf j').hom := by
        dsimp [eOf]
        have h2 := congrArg
          (fun k => (Scheme.ΓSpecIso B').inv ≫ k ≫ (Scheme.ΓSpecIso C').hom) happ
        simp only [AlgebraicGeometry.Spec.map_appTop, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
        exact h2
      have hx := congrArg (fun φ : B' ⟶ C' => φ x) hring
      have hbi : b i x = (eOf i').hom.hom x :=
        congrArg (fun φ : B →+* B => φ x) (eOf i').commRingCatIsoToRingEquiv_toRingHom
      have hbj : b j (f x) = (eOf j').hom.hom (f x) :=
        congrArg (fun φ : C →+* C => φ (f x)) (eOf j').commRingCatIsoToRingEquiv_toRingHom
      rw [hbi, hbj]
      exact hx
    have hid := natural_ring_auto_eq_id b hb_nat (RingHom.id A)
    have heid : (eOf (𝟙 A)).hom = 𝟙 A := by
      apply ConcreteCategory.ext
      apply RingHom.ext
      intro x
      have hx : b (RingHom.id A) x = x := congrArg (fun e : A ≃+* A => e x) hid
      have hbi : b (RingHom.id A) x = (eOf (𝟙 A)).hom.hom x :=
        congrArg (fun φ : A →+* A => φ x)
          (eOf (B := A) (𝟙 A)).commRingCatIsoToRingEquiv_toRingHom
      exact hbi.symm.trans hx
    have hspec_id : Spec.map (𝟙 A) ≫ h = h := by
      rw [Spec.map_id, Category.id_comp]
    apply spec_auto_eq_id_of_transport (g h)
    simpa [eOf, hspec_id] using heid
  let az : z.base ≅ z.base := a.app z
  change az.hom = 𝟙 z.base
  apply scheme_auto_eq_id_of_affineOpens az
  intro U _ j _
  have hU : (g j).hom = 𝟙 U := by
    have hsp := hSpec Γ(U, ⊤) (U.isoSpec.inv ≫ j)
    have hnat := hg_nat (U.isoSpec.inv ≫ j) U.isoSpec.hom
    rw [hsp, Category.comp_id, Iso.hom_inv_id_assoc] at hnat
    have hcancel := congrArg (fun f => f ≫ U.isoSpec.inv) hnat
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hcancel
    exact hcancel.symm
  change j ≫ a.hom.app z = j
  rw [hg_base j, hU, Category.id_comp]

/-- Between any two functors from the CoGrothendieck total category of a `Cat`-valued
pseudofunctor on schemes to `Scheme`, if the source is naturally isomorphic to the forgetful
functor, then there is at most one natural isomorphism between them. -/
theorem forget_natIso_unique
    (D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})
    {F G : Pseudofunctor.CoGrothendieck D ⥤ Scheme.{u}}
    (hF : Nonempty (F ≅ Pseudofunctor.CoGrothendieck.forget D))
    (α β : F ≅ G) :
    α = β := by
  obtain ⟨eF⟩ := hF
  ext z
  have h : (eF.symm ≪≫ α ≪≫ β.symm ≪≫ eF).hom.app z =
      𝟙 ((Pseudofunctor.CoGrothendieck.forget D).obj z) :=
    forget_auto_trivial D (eF.symm ≪≫ α ≪≫ β.symm ≪≫ eF) z
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at h
  have h1 := congrArg (fun k => eF.hom.app z ≫ k ≫ eF.inv.app z ≫ β.hom.app z) h
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp,
    Iso.inv_hom_id_app, Category.comp_id] at h1
  exact h1

end HodgeAtoms
