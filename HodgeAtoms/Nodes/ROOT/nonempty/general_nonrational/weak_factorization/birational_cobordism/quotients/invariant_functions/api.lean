module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.pushforward_comorphism_square

/-!
API for `invariantFunctions`: the fork condition for the action and projection
pullbacks, and the characterization of the canonical comparison by the equalizer lift.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The pullback comparison from `O_Q` agrees under the two pullbacks along the action
and the projection. -/
theorem invariantFunctions_hp {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W Q : Scheme.{u}} (w : W ⟶ S) (q : Q ⟶ S) (act : ModObj G (Over.mk w))
    (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi) :
    ((ObjectProperty.homMk pi.left.c) :
      Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf) ≫
        ((TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
          (⟨(letI := act; (γ[G, Over.mk w]).left).c⟩ :
            W.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
              (letI := act; (γ[G, Over.mk w]).left).base).obj ((G ⊗ Over.mk w).left).sheaf) ≫
          eqToHom (congrArg (fun f : (G ⊗ Over.mk w).left ⟶ Q =>
            (TopCat.Sheaf.pushforward CommRingCat f.base).obj
              ((G ⊗ Over.mk w).left).sheaf) (congrArg Over.Hom.left invariant))) =
      ((ObjectProperty.homMk pi.left.c) :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf) ≫
        ((TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
          (⟨(snd G (Over.mk w)).left.c⟩ :
            W.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
              (snd G (Over.mk w)).left.base).obj ((G ⊗ Over.mk w).left).sheaf)) := by
  have hc : ∀ (f g : (G ⊗ Over.mk w).left ⟶ Q) (he : f = g),
      (ObjectProperty.homMk f.c : Q.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj
          ((G ⊗ Over.mk w).left).sheaf) ≫
        eqToHom (congrArg (fun k : (G ⊗ Over.mk w).left ⟶ Q =>
          (TopCat.Sheaf.pushforward CommRingCat k.base).obj
            ((G ⊗ Over.mk w).left).sheaf) he) =
        ObjectProperty.homMk g.c := by
    intro f g he
    subst g
    exact Category.comp_id _
  exact hc ((letI := act; (γ[G, Over.mk w]).left) ≫ pi.left)
    ((snd G (Over.mk w)).left ≫ pi.left) (congrArg Over.Hom.left invariant)

/-- The canonical comparison of `invariantFunctions` is an isomorphism if and only if
the equalizer lift of the pullback comparison through the action and projection
pullbacks is an isomorphism. -/
theorem invariantFunctions_snd_fst_isIso {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W Q : Scheme.{u}} (w : W ⟶ S) (q : Q ⟶ S) (act : ModObj G (Over.mk w))
    (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi) :
    IsIso (invariantFunctions w q act pi invariant).2.1 ↔
      IsIso (Limits.equalizer.lift
        ((ObjectProperty.homMk pi.left.c) :
          Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf)
        (invariantFunctions_hp w q act pi invariant)) :=
  Iff.rfl

/-- The forward comorphism of a scheme isomorphism is an isomorphism of structure sheaves. -/
private theorem sheafHom_isIso_comorphism {W W' : Scheme.{u}} (eta : W ⟶ W') [IsIso eta] :
    IsIso (ObjectProperty.homMk eta.toLRSHom.c :
      W'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat eta.base).obj W.sheaf) := by
  let psi :=
    @CategoryTheory.inv _ _ _ _ eta.toLRSHom.c
      (PresheafedSpace.c_isIso_of_iso eta.toLRSHom.toHom)
  exact Iso.isIso_hom
    ({ hom := ObjectProperty.homMk eta.toLRSHom.c
       inv := ObjectProperty.homMk psi
       hom_inv_id := by
         apply CategoryTheory.Sheaf.hom_ext
         exact @IsIso.hom_inv_id _ _ _ _ eta.toLRSHom.c
           (PresheafedSpace.c_isIso_of_iso eta.toLRSHom.toHom)
       inv_hom_id := by
         apply CategoryTheory.Sheaf.hom_ext
         exact @IsIso.inv_hom_id _ _ _ _ eta.toLRSHom.c
           (PresheafedSpace.c_isIso_of_iso eta.toLRSHom.toHom) } :
      W'.sheaf ≅ (TopCat.Sheaf.pushforward CommRingCat eta.base).obj W.sheaf)

/-- An isomorphism of parallel pairs carries an isomorphic equalizer lift. -/
private theorem equalizer_lift_isIso_of_iso_square
    {C : Type*} [Category C] {A B A' B' X : C}
    (a b : A ⟶ B) (a' b' : A' ⟶ B')
    (α : A ⟶ A') (β : B ⟶ B')
    (haβ : a ≫ β = α ≫ a') (hbβ : b ≫ β = α ≫ b')
    [IsIso α] [IsIso β]
    (p : X ⟶ A) (p' : X ⟶ A')
    (hp : p ≫ a = p ≫ b) (hp' : p' ≫ a' = p' ≫ b')
    (hpα : p ≫ α = p')
    [HasEqualizer a b] [HasEqualizer a' b']
    [IsIso (equalizer.lift p' hp')] :
    IsIso (equalizer.lift p hp) := by
  let φ : parallelPair a b ⟶ parallelPair a' b' :=
    parallelPairHom a b a' b' α β haβ hbβ
  have : ∀ j, IsIso (φ.app j) := by
    intro j
    cases j
    · rw [show φ.app WalkingParallelPair.zero = α from
        parallelPairHom_app_zero a b a' b' α β haβ hbβ]
      infer_instance
    · rw [show φ.app WalkingParallelPair.one = β from
        parallelPairHom_app_one a b a' b' α β haβ hbβ]
      infer_instance
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  let w : parallelPair a b ≅ parallelPair a' b' := asIso φ
  let e : equalizer a b ≅ equalizer a' b' := HasLimit.isoOfNatIso w
  have happ : w.hom.app WalkingParallelPair.zero = α :=
    parallelPairHom_app_zero a b a' b' α β haβ hbβ
  have hι : e.hom ≫ equalizer.ι a' b' = equalizer.ι a b ≫ α := by
    rw [HasLimit.isoOfNatIso_hom_π, happ]
  have hcomp : equalizer.lift p hp ≫ e.hom = equalizer.lift p' hp' := by
    apply equalizer.hom_ext
    calc (equalizer.lift p hp ≫ e.hom) ≫ equalizer.ι a' b'
        = equalizer.lift p hp ≫ (e.hom ≫ equalizer.ι a' b') := Category.assoc _ _ _
      _ = equalizer.lift p hp ≫ (equalizer.ι a b ≫ α) := by rw [hι]
      _ = (equalizer.lift p hp ≫ equalizer.ι a b) ≫ α := (Category.assoc _ _ _).symm
      _ = p ≫ α := by rw [equalizer.lift_ι]
      _ = p' := hpα
      _ = equalizer.lift p' hp' ≫ equalizer.ι a' b' := (equalizer.lift_ι p' hp').symm
  have hceq : equalizer.lift p hp = equalizer.lift p' hp' ≫ e.inv := by
    rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hceq]
  infer_instance

/-- Pullback along `pit` equals pullback along `pio` after transport by the inverse
comorphism, when `pit = eta ≫ pio`. -/
private theorem invariantFunctions_comparison_natural
    {W W' Q : Scheme.{u}} (eta : W ⟶ W') (pit : W ⟶ Q) (pio : W' ⟶ Q)
    [IsIso eta] (hpi : pit = eta ≫ pio) :
    (ObjectProperty.homMk pit.c :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pit.base).obj W.sheaf) ≫
      (eqToHom (congrArg (fun f : W ⟶ Q =>
          (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf) hpi) ≫
        (TopCat.Sheaf.pushforward CommRingCat pio.base).map
          (⟨@CategoryTheory.inv _ _ _ _ eta.c
              (PresheafedSpace.c_isIso_of_iso eta.toPshHom)⟩ :
            (TopCat.Sheaf.pushforward CommRingCat eta.base).obj W.sheaf ⟶ W'.sheaf)) =
      (ObjectProperty.homMk pio.c :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pio.base).obj W'.sheaf) := by
  let E :=
    eqToHom (congrArg (fun F => F.obj)
      (congrArg (fun f : W ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf) hpi))
  let etaInv :=
    @CategoryTheory.inv _ _ _ _ eta.c (PresheafedSpace.c_isIso_of_iso eta.toPshHom)
  let pushPi := TopCat.Presheaf.pushforward CommRingCat pio.base
  have move : pit.c ≫ E = (eta ≫ pio).c := by
    subst hpi
    exact Category.comp_id _
  have hc : (eta ≫ pio).c = pio.c ≫ pushPi.map eta.c := by
    simpa [Scheme.Hom.comp_toLRSHom] using
      LocallyRingedSpace.comp_c eta.toLRSHom pio.toLRSHom
  have presheaf_eq : pit.c ≫ E ≫ pushPi.map etaInv = pio.c :=
    calc
      pit.c ≫ E ≫ pushPi.map etaInv
        = (pit.c ≫ E) ≫ pushPi.map etaInv := (Category.assoc pit.c E (pushPi.map etaInv)).symm
      _ = (eta ≫ pio).c ≫ pushPi.map etaInv := congrArg (· ≫ pushPi.map etaInv) move
      _ = (pio.c ≫ pushPi.map eta.c) ≫ pushPi.map etaInv := congrArg (· ≫ pushPi.map etaInv) hc
      _ = pio.c ≫ (pushPi.map eta.c ≫ pushPi.map etaInv) :=
        Category.assoc pio.c (pushPi.map eta.c) (pushPi.map etaInv)
      _ = pio.c ≫ pushPi.map (eta.c ≫ etaInv) :=
        congrArg (pio.c ≫ ·) (Functor.map_comp pushPi eta.c etaInv).symm
      _ = pio.c ≫ pushPi.map (𝟙 _) :=
        congrArg (fun u => pio.c ≫ pushPi.map u)
          (@IsIso.hom_inv_id _ _ _ _ eta.c (PresheafedSpace.c_isIso_of_iso eta.toPshHom))
      _ = pio.c ≫ 𝟙 _ := congrArg (pio.c ≫ ·) (CategoryTheory.Functor.map_id pushPi _)
      _ = pio.c := Category.comp_id pio.c
  have rhs_hom :
      ((ObjectProperty.homMk pio.c :
          Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pio.base).obj W'.sheaf)).hom =
        pio.c :=
    rfl
  apply Sheaf.hom_ext
  have comp_hom {X Y Z : TopCat.Sheaf CommRingCat.{u} Q.toPresheafedSpace.carrier}
      (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
  have map_hom {X Y : TopCat} (f : X ⟶ Y)
      {F G : TopCat.Sheaf CommRingCat.{u} X} (m : F ⟶ G) :
      ((TopCat.Sheaf.pushforward CommRingCat.{u} f).map m).hom =
        (TopCat.Presheaf.pushforward CommRingCat.{u} f).map m.hom :=
    TopCat.Sheaf.pushforward_map f m
  have eqToHom_hom
      {X Y : TopCat.Sheaf CommRingCat.{u} Q.toPresheafedSpace.carrier} (e : X = Y) :
      (eqToHom e).hom = eqToHom (congrArg (fun F => F.obj) e) := by
    cases e
    rfl
  erw [comp_hom, comp_hom, map_hom, eqToHom_hom, ObjectProperty.homMk_hom]
  exact presheaf_eq.trans rhs_hom.symm

/-- The invariant-function equalizer lift transports along an equivariant isomorphism. -/
private theorem invariantFunctions_equalizer_isIso_transport
    {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W W' Q : Scheme.{u}} {w : W ⟶ S} {w' : W' ⟶ S} {q : Q ⟶ S}
    [ModObj G (Over.mk w)] [ModObj G (Over.mk w')]
    (e : Over.mk w' ≅ Over.mk w) [IsModHom G e.hom]
    (π' : Over.mk w' ⟶ Over.mk q)
    (inv' : γ[G, Over.mk w'] ≫ π' = snd G (Over.mk w') ≫ π')
    (hinv : γ[G, Over.mk w] ≫ (e.inv ≫ π') =
      snd G (Over.mk w) ≫ (e.inv ≫ π'))
    (hiso' : IsIso (equalizer.lift
      ((ObjectProperty.homMk π'.left.c) :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.left.base).obj W'.sheaf)
      (invariantFunctions_hp w' q _ π' inv'))) :
    IsIso (equalizer.lift
      ((ObjectProperty.homMk (e.inv ≫ π').left.c) :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat (e.inv ≫ π').left.base).obj W.sheaf)
      (invariantFunctions_hp w q _ (e.inv ≫ π') hinv)) := by
  haveI : IsIso e.inv := Iso.isIso_inv e
  haveI : IsIso (G ◁ e.inv) := MonoidalCategory.whiskerLeft_isIso G e.inv
  haveI : IsIso e.inv.left := inferInstance
  haveI : IsIso (G ◁ e.inv).left := inferInstance
  have hhh : (snd G (Over.mk w)).left ≫ (e.inv ≫ π').left =
      (G ◁ e.inv).left ≫ ((snd G (Over.mk w')).left ≫ π'.left) := by
    have hρ : (snd G (Over.mk w)).left ≫ e.inv.left =
        (G ◁ e.inv).left ≫ (snd G (Over.mk w')).left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G e.inv).symm
    rw [show (e.inv ≫ π').left = e.inv.left ≫ π'.left from rfl,
      ← Category.assoc, hρ, Category.assoc]
  haveI hη : IsIso (⟨@CategoryTheory.inv _ _ _ _ e.inv.left.c
        (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)⟩ :
      (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ⟶ W'.sheaf) := by
    exact Iso.isIso_hom
      ({ hom := (⟨@CategoryTheory.inv _ _ _ _ e.inv.left.c
            (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ⟶ W'.sheaf)
         inv := ObjectProperty.homMk e.inv.left.toLRSHom.c
         hom_inv_id := by
           apply Sheaf.hom_ext
           exact @IsIso.inv_hom_id _ _ _ _ e.inv.left.c
             (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)
         inv_hom_id := by
           apply Sheaf.hom_ext
           exact @IsIso.hom_inv_id _ _ _ _ e.inv.left.c
             (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom) } :
        (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ≅ W'.sheaf)
  haveI hφ : IsIso (⟨@CategoryTheory.inv _ _ _ _ (G ◁ e.inv).left.c
        (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)⟩ :
      (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
          (G ⊗ Over.mk w).left.sheaf ⟶ (G ⊗ Over.mk w').left.sheaf) := by
    exact Iso.isIso_hom
      ({ hom := (⟨@CategoryTheory.inv _ _ _ _ (G ◁ e.inv).left.c
            (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
            (G ⊗ Over.mk w).left.sheaf ⟶ (G ⊗ Over.mk w').left.sheaf)
         inv := ObjectProperty.homMk (G ◁ e.inv).left.toLRSHom.c
         hom_inv_id := by
           apply Sheaf.hom_ext
           exact @IsIso.inv_hom_id _ _ _ _ (G ◁ e.inv).left.c
             (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)
         inv_hom_id := by
           apply Sheaf.hom_ext
           exact @IsIso.hom_inv_id _ _ _ _ (G ◁ e.inv).left.c
             (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom) } :
        (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
          (G ⊗ Over.mk w).left.sheaf ≅ (G ⊗ Over.mk w').left.sheaf)
  haveI hα : IsIso (eqToHom (congrArg (fun f : W ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf)
      (show (e.inv ≫ π').left = e.inv.left ≫ π'.left from rfl)) ≫
      (TopCat.Sheaf.pushforward CommRingCat π'.left.base).map
        (⟨@CategoryTheory.inv _ _ _ _ e.inv.left.c
            (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ⟶ W'.sheaf)) := by
    haveI heq : IsIso (eqToHom (congrArg (fun f : W ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf)
      (show (e.inv ≫ π').left = e.inv.left ≫ π'.left from rfl))) := inferInstance
    haveI hmap : IsIso ((TopCat.Sheaf.pushforward CommRingCat π'.left.base).map
        (⟨@CategoryTheory.inv _ _ _ _ e.inv.left.c
            (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ⟶ W'.sheaf)) :=
      inferInstance
    exact IsIso.comp_isIso' heq hmap
  haveI hβ : IsIso (eqToHom (congrArg (fun f : (G ⊗ Over.mk w).left ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj (G ⊗ Over.mk w).left.sheaf) hhh) ≫
      (TopCat.Sheaf.pushforward CommRingCat ((snd G (Over.mk w')).left ≫ π'.left).base).map
        (⟨@CategoryTheory.inv _ _ _ _ (G ◁ e.inv).left.c
            (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
            (G ⊗ Over.mk w).left.sheaf ⟶ (G ⊗ Over.mk w').left.sheaf)) := by
    haveI heq : IsIso (eqToHom (congrArg (fun f : (G ⊗ Over.mk w).left ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj (G ⊗ Over.mk w).left.sheaf) hhh)) :=
      inferInstance
    haveI hmap : IsIso ((TopCat.Sheaf.pushforward CommRingCat ((snd G (Over.mk w')).left ≫ π'.left).base).map
        (⟨@CategoryTheory.inv _ _ _ _ (G ◁ e.inv).left.c
            (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
            (G ⊗ Over.mk w).left.sheaf ⟶ (G ⊗ Over.mk w').left.sheaf)) :=
      inferInstance
    exact IsIso.comp_isIso' heq hmap
  haveI := hiso'
  exact @equalizer_lift_isIso_of_iso_square _ _ _ _ _ _ _ _ _ _ _
    (eqToHom (congrArg (fun f : W ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf)
      (show (e.inv ≫ π').left = e.inv.left ≫ π'.left from rfl)) ≫
      (TopCat.Sheaf.pushforward CommRingCat π'.left.base).map
        (⟨@CategoryTheory.inv _ _ _ _ e.inv.left.c
            (PresheafedSpace.c_isIso_of_iso e.inv.left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat e.inv.left.base).obj W.sheaf ⟶ W'.sheaf))
    (eqToHom (congrArg (fun f : (G ⊗ Over.mk w).left ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj (G ⊗ Over.mk w).left.sheaf) hhh) ≫
      (TopCat.Sheaf.pushforward CommRingCat ((snd G (Over.mk w')).left ≫ π'.left).base).map
        (⟨@CategoryTheory.inv _ _ _ _ (G ◁ e.inv).left.c
            (PresheafedSpace.c_isIso_of_iso (G ◁ e.inv).left.toPshHom)⟩ :
          (TopCat.Sheaf.pushforward CommRingCat (G ◁ e.inv).left.base).obj
            (G ⊗ Over.mk w).left.sheaf ⟶ (G ⊗ Over.mk w').left.sheaf))
    (pushforwardComorphism_square (G ◁ e.inv).left e.inv.left
      (γ[G, Over.mk w]).left (γ[G, Over.mk w']).left
      (e.inv ≫ π').left π'.left
      ((snd G (Over.mk w)).left ≫ (e.inv ≫ π').left)
      ((snd G (Over.mk w')).left ≫ π'.left)
      (congrArg Over.Hom.left (IsModHom.smul_hom (f := e.inv)))
      rfl
      (congrArg Over.Hom.left hinv)
      (congrArg Over.Hom.left inv')
      hhh)
    (pushforwardComorphism_square (G ◁ e.inv).left e.inv.left
      (snd G (Over.mk w)).left (snd G (Over.mk w')).left
      (e.inv ≫ π').left π'.left
      ((snd G (Over.mk w)).left ≫ (e.inv ≫ π').left)
      ((snd G (Over.mk w')).left ≫ π'.left)
      (congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G e.inv).symm)
      rfl rfl rfl hhh)
    hα hβ _ _
    (invariantFunctions_hp w q _ (e.inv ≫ π') hinv)
    (invariantFunctions_hp w' q _ π' inv')
    (invariantFunctions_comparison_natural e.inv.left (e.inv ≫ π').left π'.left rfl)
    _ _ hiso'

/-- Transport of the invariant-function comparison along an equivariant
isomorphism: the transported morphism remains invariant, and if the
comparison for the original morphism is an isomorphism then so is the
comparison for the transported morphism. -/
theorem invariantFunctions_isIso_of_equivariantIso
    {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W W' Q : Scheme.{u}} {w : W ⟶ S} {w' : W' ⟶ S} {q : Q ⟶ S}
    [ModObj G (Over.mk w)] [ModObj G (Over.mk w')]
    (e : Over.mk w' ≅ Over.mk w) [IsModHom G e.hom]
    (π' : Over.mk w' ⟶ Over.mk q)
    (inv' : γ[G, Over.mk w'] ≫ π' = snd G (Over.mk w') ≫ π') :
    ∃ inv : γ[G, Over.mk w] ≫ (e.inv ≫ π') =
        snd G (Over.mk w) ≫ (e.inv ≫ π'),
      (IsIso (invariantFunctions w' q _ π' inv').2.1 →
        IsIso (invariantFunctions w q _ (e.inv ≫ π') inv).2.1) := by
  haveI : IsIso e.hom := Iso.isIso_hom e
  haveI : IsIso (G ◁ e.hom) := MonoidalCategory.whiskerLeft_isIso G e.hom
  have hinv : γ[G, Over.mk w] ≫ (e.inv ≫ π') =
      snd G (Over.mk w) ≫ (e.inv ≫ π') := by
    apply (cancel_epi (G ◁ e.hom)).1
    have hsmul : γ[G, Over.mk w'] ≫ e.hom = (G ◁ e.hom) ≫ γ[G, Over.mk w] :=
      IsModHom.smul_hom
    calc (G ◁ e.hom) ≫ (γ[G, Over.mk w] ≫ (e.inv ≫ π'))
        = ((G ◁ e.hom) ≫ γ[G, Over.mk w]) ≫ (e.inv ≫ π') :=
          (Category.assoc _ _ _).symm
      _ = (γ[G, Over.mk w'] ≫ e.hom) ≫ (e.inv ≫ π') := by
          rw [hsmul]
      _ = γ[G, Over.mk w'] ≫ π' := by
          rw [← Category.assoc, Category.assoc _ e.hom e.inv, e.hom_inv_id, Category.comp_id]
      _ = snd G (Over.mk w') ≫ π' := inv'
      _ = (snd G (Over.mk w') ≫ e.hom) ≫ (e.inv ≫ π') := by
          rw [← Category.assoc, Category.assoc _ e.hom e.inv, e.hom_inv_id, Category.comp_id]
      _ = (G ◁ e.hom) ≫ (snd G (Over.mk w) ≫ (e.inv ≫ π')) := by
          rw [← CartesianMonoidalCategory.whiskerLeft_snd]
          exact Category.assoc _ _ _
  refine ⟨hinv, fun hiso' => ?_⟩
  have hiso_lift' : IsIso (equalizer.lift
      ((ObjectProperty.homMk π'.left.c) :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π'.left.base).obj W'.sheaf)
      (invariantFunctions_hp w' q _ π' inv')) :=
    (invariantFunctions_snd_fst_isIso w' q _ π' inv').mp hiso'
  rw [invariantFunctions_snd_fst_isIso]
  exact invariantFunctions_equalizer_isIso_transport e π' inv' hinv hiso_lift'

end HodgeAtoms

