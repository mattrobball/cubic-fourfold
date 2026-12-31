module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.Basic
public import TauCeti.RingTheory.Etale.Lifting

open CategoryTheory

namespace HodgeAtoms.Stack

universe w u v

/-- On indexed charts, compatible formally étale algebra maps lift uniquely and
compatibly through a square-zero algebra extension. -/
public theorem affineObstruction_extension_chart
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {A : Type v} [CommRing A]
    {A₀ O : Sheaf J CommRingCat.{w}} {a : A₀ ⟶ O}
    {M : SheafOfModules.{w}
      ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj O)}
    (E : Stacks.Deformation.AlgebraExtension a M)
    {D : Type u} [SmallCategory D] (φ : D ⥤ Cᵒᵖ)
    [∀ Y : D, Algebra A (E.extension.obj.obj (φ.obj Y))]
    [∀ Y : D, Algebra A (O.obj.obj (φ.obj Y))]
    (hred : ∀ (Y : D) (r : A),
      (E.reduction.hom.app (φ.obj Y)) (algebraMap A (E.extension.obj.obj (φ.obj Y)) r) =
        algebraMap A (O.obj.obj (φ.obj Y)) r)
    (hsurj : ∀ Y : D,
      Function.Surjective (E.reduction.hom.app (φ.obj Y)).hom)
    (hresE : ∀ {Y Z : D} (g : Y ⟶ Z) (r : A),
      E.extension.obj.map (φ.map g)
          (algebraMap A (E.extension.obj.obj (φ.obj Y)) r) =
        algebraMap A (E.extension.obj.obj (φ.obj Z)) r)
    (hresO : ∀ {Y Z : D} (g : Y ⟶ Z) (r : A),
      O.obj.map (φ.map g) (algebraMap A (O.obj.obj (φ.obj Y)) r) =
        algebraMap A (O.obj.obj (φ.obj Z)) r)
    (K : Cᵒᵖ ⥤ CommRingCat.{w})
    [∀ Y : D, Algebra A (K.obj (φ.obj Y))]
    [∀ Y : D, Algebra.FormallyEtale A (K.obj (φ.obj Y))]
    (hresK : ∀ {Y Z : D} (g : Y ⟶ Z) (r : A),
      K.map (φ.map g) (algebraMap A (K.obj (φ.obj Y)) r) =
        algebraMap A (K.obj (φ.obj Z)) r)
    (s : K ⟶ O.obj)
    (hs : ∀ (Y : D) (r : A),
      s.app (φ.obj Y) (algebraMap A (K.obj (φ.obj Y)) r) =
        algebraMap A (O.obj.obj (φ.obj Y)) r) :
    ∃ t : φ ⋙ K ⟶ φ ⋙ E.extension.obj,
      t ≫ φ.whiskerLeft E.reduction.hom = φ.whiskerLeft s ∧
        ∀ (Y : D) (r : A),
          t.app Y (algebraMap A (K.obj (φ.obj Y)) r) =
            algebraMap A (E.extension.obj.obj (φ.obj Y)) r := by
  classical
  let red : ∀ Y : D,
      E.extension.obj.obj (φ.obj Y) →ₐ[A] O.obj.obj (φ.obj Y) := fun Y =>
    AlgHom.mk' (E.reduction.hom.app (φ.obj Y)).hom (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rw [hred Y c])
  let sAlg : ∀ Y : D, K.obj (φ.obj Y) →ₐ[A] O.obj.obj (φ.obj Y) := fun Y =>
    AlgHom.mk' (s.app (φ.obj Y)).hom (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rw [hs Y c])
  have hLift : ∀ Y : D,
      ∃! ρ : K.obj (φ.obj Y) →ₐ[A] E.extension.obj.obj (φ.obj Y),
        (red Y).comp ρ = sAlg Y := by
    intro Y
    refine Algebra.FormallyEtale.existsUnique_lift_of_surjective (red Y) (hsurj Y) ?_ (sAlg Y)
    exact ⟨2, E.squareZero (φ.obj Y)⟩
  let ρ : ∀ Y : D, K.obj (φ.obj Y) →ₐ[A] E.extension.obj.obj (φ.obj Y) :=
    fun Y => Classical.choose (hLift Y)
  have hρ : ∀ Y : D, (red Y).comp (ρ Y) = sAlg Y :=
    fun Y => (Classical.choose_spec (hLift Y)).1
  have huniq : ∀ (X Z : D)
      (f g : K.obj (φ.obj X) →ₐ[A] E.extension.obj.obj (φ.obj Z)),
      (red Z).comp f = (red Z).comp g → f = g := by
    intro X Z f g hfg
    obtain ⟨ρ₀, _, huniq₀⟩ :=
      Algebra.FormallyEtale.existsUnique_lift_of_surjective (red Z) (hsurj Z)
        ⟨2, E.squareZero (φ.obj Z)⟩ ((red Z).comp f)
    exact (huniq₀ f rfl).trans (huniq₀ g hfg.symm).symm
  let tApp : ∀ Y : D, K.obj (φ.obj Y) ⟶ E.extension.obj.obj (φ.obj Y) :=
    fun Y => CommRingCat.ofHom
      (ρ Y : K.obj (φ.obj Y) →+* E.extension.obj.obj (φ.obj Y))
  let t : φ ⋙ K ⟶ φ ⋙ E.extension.obj :=
    { app := tApp
      naturality := fun {Y Z} g => by
        let kMap : K.obj (φ.obj Y) →ₐ[A] K.obj (φ.obj Z) :=
          AlgHom.mk' (K.map (φ.map g)).hom (fun c x => by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul]
            rw [hresK g c])
        let eMap : E.extension.obj.obj (φ.obj Y) →ₐ[A]
            E.extension.obj.obj (φ.obj Z) :=
          AlgHom.mk' (E.extension.obj.map (φ.map g)).hom (fun c x => by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul]
            rw [hresE g c])
        let oMap : O.obj.obj (φ.obj Y) →ₐ[A] O.obj.obj (φ.obj Z) :=
          AlgHom.mk' (O.obj.map (φ.map g)).hom (fun c x => by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul]
            rw [hresO g c])
        let L : K.obj (φ.obj Y) →ₐ[A] E.extension.obj.obj (φ.obj Z) :=
          (ρ Z).comp kMap
        let R : K.obj (φ.obj Y) →ₐ[A] E.extension.obj.obj (φ.obj Z) :=
          eMap.comp (ρ Y)
        have hL : (red Z).comp L = (sAlg Z).comp kMap := by
          apply AlgHom.ext
          intro x
          change (red Z) ((ρ Z) (K.map (φ.map g) x)) =
            sAlg Z (K.map (φ.map g) x)
          have h := AlgHom.congr_fun (hρ Z) (K.map (φ.map g) x)
          simpa [red] using h
        have hredNat : (red Z).comp eMap = oMap.comp (red Y) := by
          apply AlgHom.ext
          intro x
          change E.reduction.hom.app (φ.obj Z)
              (E.extension.obj.map (φ.map g) x) =
            O.obj.map (φ.map g) (E.reduction.hom.app (φ.obj Y) x)
          exact E.reduction.hom.naturality_apply (φ.map g) x
        have hR : (red Z).comp R = (sAlg Z).comp kMap := by
          apply AlgHom.ext
          intro x
          have h1 := AlgHom.congr_fun hredNat ((ρ Y) x)
          have hy := AlgHom.congr_fun (hρ Y) x
          change (red Y) ((ρ Y) x) = sAlg Y x at hy
          have hnatS := s.naturality_apply (φ.map g) x
          calc
            ((red Z).comp R) x = (red Z) (eMap ((ρ Y) x)) := rfl
            _ = oMap ((red Y) ((ρ Y) x)) := h1
            _ = oMap (sAlg Y x) := by rw [hy]
            _ = (sAlg Z) (kMap x) := by
                change O.obj.map (φ.map g) (s.app (φ.obj Y) x) =
                  s.app (φ.obj Z) (K.map (φ.map g) x)
                exact hnatS.symm
            _ = ((sAlg Z).comp kMap) x := rfl
        have hLR : L = R :=
          (huniq Y Z L R (hL.trans hR.symm))
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change (ρ Z) (K.map (φ.map g) x) =
          E.extension.obj.map (φ.map g) ((ρ Y) x)
        simpa [L, R, kMap, eMap] using AlgHom.congr_fun hLR x }
  refine ⟨t, ?_, ?_⟩
  · apply NatTrans.ext
    funext Y
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have h := AlgHom.congr_fun (hρ Y) x
    change (red Y) ((ρ Y) x) = sAlg Y x at h
    change (E.reduction.hom.app (φ.obj Y)) (t.app Y x) = s.app (φ.obj Y) x
    exact h
  · intro Y r
    exact (ρ Y).commutes r

end HodgeAtoms.Stack
