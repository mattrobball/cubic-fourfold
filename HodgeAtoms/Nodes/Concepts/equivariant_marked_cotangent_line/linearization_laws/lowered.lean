module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

section General

variable {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟]

/-- Conjugate a morphism `U Ω ⟶ U' Ω'` by two composition isomorphisms `S ⋙ F ≅ V` and
`S ⋙ F' ≅ V'`, where `U Ω = V Ω` and `U' Ω' = V' Ω'`. -/
private def lowerHom {S : 𝒜 ⥤ ℬ} {F F' : ℬ ⥤ 𝒞} {U U' V V' : 𝒜 ⥤ 𝒞} (c : S ⋙ F ≅ V)
    (c' : S ⋙ F' ≅ V') {Ω Ω' : 𝒜} (e : U.obj Ω = V.obj Ω) (e' : U'.obj Ω' = V'.obj Ω')
    (φ : U.obj Ω ⟶ U'.obj Ω') : F.obj (S.obj Ω) ⟶ F'.obj (S.obj Ω') :=
  c.hom.app Ω ≫ eqToHom e.symm ≫ φ ≫ eqToHom e' ≫ c'.inv.app Ω'

private theorem lowerHom_comp {S : 𝒜 ⥤ ℬ} {F F' F'' : ℬ ⥤ 𝒞} {U U' U'' V V' V'' : 𝒜 ⥤ 𝒞}
    (c : S ⋙ F ≅ V) (c' : S ⋙ F' ≅ V') (c'' : S ⋙ F'' ≅ V'') {Ω Ω' Ω'' : 𝒜}
    (e : U.obj Ω = V.obj Ω) (e' : U'.obj Ω' = V'.obj Ω') (e'' : U''.obj Ω'' = V''.obj Ω'')
    (φ : U.obj Ω ⟶ U'.obj Ω') (ψ : U'.obj Ω' ⟶ U''.obj Ω'') :
    lowerHom c c'' e e'' (φ ≫ ψ) = lowerHom c c' e e' φ ≫ lowerHom c' c'' e' e'' ψ := by
  have h : c'.inv.app Ω' ≫ c'.hom.app Ω' ≫ eqToHom e'.symm = eqToHom e'.symm := by simp
  unfold lowerHom
  simp only [Category.assoc]
  erw [reassoc_of% h]
  simp

private theorem lowerHom_eqToHom {S : 𝒜 ⥤ ℬ} {F : ℬ ⥤ 𝒞} {U U' V : 𝒜 ⥤ 𝒞} (c : S ⋙ F ≅ V)
    {Ω : 𝒜} (e : U.obj Ω = V.obj Ω) (e' : U'.obj Ω = V.obj Ω) (h : U.obj Ω = U'.obj Ω) :
    lowerHom c c e e' (eqToHom h) = 𝟙 (F.obj (S.obj Ω)) := by
  unfold lowerHom
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact Iso.hom_inv_id_app c Ω

/-- Conjugating by the two sides of a square of isomorphisms. -/
private theorem conjugate_square {P P' Q Q' R R' V V' : 𝒜}
    (κ : P ≅ Q) (β : Q ≅ R) (a : P ≅ V) (b : V ≅ R)
    (κ' : P' ≅ Q') (β' : Q' ≅ R') (a' : P' ≅ V') (b' : V' ≅ R')
    (h : a.hom ≫ b.hom = κ.hom ≫ β.hom) (h' : a'.hom ≫ b'.hom = κ'.hom ≫ β'.hom) (φ : V ⟶ V') :
    κ.inv ≫ (a.hom ≫ φ ≫ a'.inv) ≫ κ'.hom = β.hom ≫ (b.inv ≫ φ ≫ b'.hom) ≫ β'.inv := by
  have h1 : κ.inv ≫ a.hom = β.hom ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : a'.inv ≫ κ'.hom = b'.hom ≫ β'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2]

/-- Applying a functor `K` to a lowered morphism is lowering the image under `K`. -/
private theorem map_lowerHom {S : 𝒜 ⥤ ℬ} {F F' : ℬ ⥤ 𝒞} {U U' : 𝒜 ⥤ 𝒞} {K : 𝒞 ⥤ 𝒟}
    {KF KF' : ℬ ⥤ 𝒟} {KU KU' W W' : 𝒜 ⥤ 𝒟} (c : S ⋙ F ≅ U) (c' : S ⋙ F' ≅ U')
    (d : F ⋙ K ≅ KF) (d' : F' ⋙ K ≅ KF') (d₂ : U ⋙ K ≅ KU) (d₂' : U' ⋙ K ≅ KU')
    (c₂ : S ⋙ KF ≅ W) (c₂' : S ⋙ KF' ≅ W') (J : W ≅ KU) (J' : W' ≅ KU') (eJ : W = KU)
    (eJ' : W' = KU') (hJ : J = eqToIso eJ) (hJ' : J' = eqToIso eJ') {Ω Ω' : 𝒜}
    (s : K.map (c.hom.app Ω) ≫ d₂.hom.app Ω =
      d.hom.app (S.obj Ω) ≫ c₂.hom.app Ω ≫ J.hom.app Ω)
    (s' : K.map (c'.hom.app Ω') ≫ d₂'.hom.app Ω' =
      d'.hom.app (S.obj Ω') ≫ c₂'.hom.app Ω' ≫ J'.hom.app Ω')
    (φ : U.obj Ω ⟶ U'.obj Ω') (m : F.obj (S.obj Ω) ⟶ F'.obj (S.obj Ω'))
    (hm : m = lowerHom c c' rfl rfl φ) (x : KF.obj (S.obj Ω) ⟶ KF'.obj (S.obj Ω'))
    (hx : x = d.inv.app (S.obj Ω) ≫ K.map m ≫ d'.hom.app (S.obj Ω'))
    (y : KU.obj Ω ⟶ KU'.obj Ω') (hy : y = d₂.inv.app Ω ≫ K.map φ ≫ d₂'.hom.app Ω')
    (e : KU.obj Ω = W.obj Ω) (e' : KU'.obj Ω' = W'.obj Ω') :
    x = lowerHom c₂ c₂' e e' y := by
  subst eJ eJ' hJ hJ' hm hx hy
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at s s'
  have h := conjugate_square (d.app (S.obj Ω)) (c₂.app Ω) (K.mapIso (c.app Ω)) (d₂.app Ω)
    (d'.app (S.obj Ω')) (c₂'.app Ω') (K.mapIso (c'.app Ω')) (d₂'.app Ω') s s' (K.map φ)
  have hK : K.map (lowerHom c c' rfl rfl φ) =
      K.map (c.hom.app Ω) ≫ K.map φ ≫ K.map (c'.inv.app Ω') := by
    simp [lowerHom]
  rw [hK]
  refine h.trans ?_
  simp [lowerHom]

/-- The isomorphism formed with the comparisons of two squares of functors is a lowered
morphism, in its two directions. -/
private theorem square_eq_lowerHom {P A : 𝒜 ⥤ 𝒞} {H : 𝒞 ⥤ 𝒟} {S : 𝒜 ⥤ ℬ} {P' A' : ℬ ⥤ 𝒟}
    {V V' W W' : 𝒜 ⥤ 𝒟} (cp : P ⋙ H ≅ V) (cp' : S ⋙ P' ≅ W) (ca : A ⋙ H ≅ V')
    (ca' : S ⋙ A' ≅ W') (I : V ≅ W) (I' : V' ≅ W') (eI : V = W) (eI' : V' = W')
    (hI : I = eqToIso eI) (hI' : I' = eqToIso eI') (sq : P ⋙ H ≅ S ⋙ P')
    (sq' : A ⋙ H ≅ S ⋙ A') (hsq : sq = cp.trans (I.trans cp'.symm))
    (hsq' : sq' = ca.trans (I'.trans ca'.symm)) {Ω : 𝒜} (θ : P.obj Ω ≅ A.obj Ω)
    (φ : V.obj Ω ⟶ V'.obj Ω) (hφ : φ = cp.inv.app Ω ≫ H.map θ.hom ≫ ca.hom.app Ω)
    (ψ : V'.obj Ω ⟶ V.obj Ω) (hψ : ψ = ca.inv.app Ω ≫ H.map θ.inv ≫ cp.hom.app Ω)
    (e : V.obj Ω = W.obj Ω) (e' : V'.obj Ω = W'.obj Ω)
    (R : P'.obj (S.obj Ω) ≅ A'.obj (S.obj Ω))
    (hR : R = (sq.app Ω).symm.trans ((H.mapIso θ).trans (sq'.app Ω))) :
    R.hom = lowerHom cp' ca' e e' φ ∧ R.inv = lowerHom ca' cp' e' e ψ := by
  subst eI eI' hI hI' hsq hsq' hφ hψ hR
  constructor <;> simp [lowerHom]

end General

/-- A morphism `u^* Ω ⟶ u'^* Ω'` of modules on `T`, where `u = f ≫ σ` and `u' = f' ≫ σ`, read as
a morphism `f^* (σ^* Ω) ⟶ f'^* (σ^* Ω')`. -/
def dmModulePullbackLower {T X C : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    (hX : IsDeligneMumford X) (hC : IsDeligneMumford C) (σ : StackInGroupoids.Hom X C)
    {f f' : StackInGroupoids.Hom T X} {u u' : StackInGroupoids.Hom T C}
    (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    {Ω Ω' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (φ : (dmModulePullback u hC hT).obj Ω ⟶ (dmModulePullback u' hC hT).obj Ω') :
    (dmModulePullback f hX hT).obj ((dmModulePullback σ hC hX).obj Ω) ⟶
      (dmModulePullback f' hX hT).obj ((dmModulePullback σ hC hX).obj Ω') :=
  lowerHom (dmModulePullbackComp f σ hT hX hC) (dmModulePullbackComp f' σ hT hX hC)
    (congrArg (fun r => (dmModulePullback r hC hT).obj Ω) hu)
    (congrArg (fun r => (dmModulePullback r hC hT).obj Ω') hu') φ

section

variable {T X C : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
  (hX : IsDeligneMumford X) (hC : IsDeligneMumford C) (σ : StackInGroupoids.Hom X C)

/-- The lowered morphism as a conjugate by two composition isomorphisms of functors. -/
private theorem dmModulePullbackLower_eq {f f' : StackInGroupoids.Hom T X}
    {u u' : StackInGroupoids.Hom T C} (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    {Ω Ω' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (φ : (dmModulePullback u hC hT).obj Ω ⟶ (dmModulePullback u' hC hT).obj Ω') :
    dmModulePullbackLower hT hX hC σ hu hu' φ =
      lowerHom (dmModulePullbackComp f σ hT hX hC) (dmModulePullbackComp f' σ hT hX hC)
        (congrArg (fun r => (dmModulePullback r hC hT).obj Ω) hu)
        (congrArg (fun r => (dmModulePullback r hC hT).obj Ω') hu') φ :=
  rfl

theorem dmModulePullbackLower_heq {f f' g g' : StackInGroupoids.Hom T X}
    {u u' v v' : StackInGroupoids.Hom T C} (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    (hv : v = g ≫ₛ σ) (hv' : v' = g' ≫ₛ σ) (hf : f = g) (hf' : f' = g')
    {Ω Ω' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {φ : (dmModulePullback u hC hT).obj Ω ⟶ (dmModulePullback u' hC hT).obj Ω'}
    {ψ : (dmModulePullback v hC hT).obj Ω ⟶ (dmModulePullback v' hC hT).obj Ω'}
    (h : HEq φ ψ) :
    HEq (dmModulePullbackLower hT hX hC σ hu hu' φ)
      (dmModulePullbackLower hT hX hC σ hv hv' ψ) := by
  subst hf hf' hu hu' hv hv'
  cases eq_of_heq h
  rfl

theorem dmModulePullbackLower_comp {f f' f'' : StackInGroupoids.Hom T X}
    {u u' u'' : StackInGroupoids.Hom T C} (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    (hu'' : u'' = f'' ≫ₛ σ)
    {Ω Ω' Ω'' : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (φ : (dmModulePullback u hC hT).obj Ω ⟶ (dmModulePullback u' hC hT).obj Ω')
    (ψ : (dmModulePullback u' hC hT).obj Ω' ⟶ (dmModulePullback u'' hC hT).obj Ω'') :
    dmModulePullbackLower hT hX hC σ hu hu'' (φ ≫ ψ) =
      dmModulePullbackLower hT hX hC σ hu hu' φ ≫
        dmModulePullbackLower hT hX hC σ hu' hu'' ψ := by
  refine (dmModulePullbackLower_eq hT hX hC σ hu hu'' (φ ≫ ψ)).trans ?_
  refine (lowerHom_comp (dmModulePullbackComp f σ hT hX hC) (dmModulePullbackComp f' σ hT hX hC)
    (dmModulePullbackComp f'' σ hT hX hC) (congrArg (fun r => (dmModulePullback r hC hT).obj Ω) hu)
    (congrArg (fun r => (dmModulePullback r hC hT).obj Ω') hu')
    (congrArg (fun r => (dmModulePullback r hC hT).obj Ω'') hu'') φ ψ).trans ?_
  exact congrArg₂ (· ≫ ·) (dmModulePullbackLower_eq hT hX hC σ hu hu' φ).symm
    (dmModulePullbackLower_eq hT hX hC σ hu' hu'' ψ).symm

theorem dmModulePullbackLower_eqToHom {f f' : StackInGroupoids.Hom T X}
    {u u' : StackInGroupoids.Hom T C} (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    (hf : f = f') (h : u = u')
    (Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))) :
    dmModulePullbackLower hT hX hC σ hu hu'
        (eqToHom (congrArg (fun r => (dmModulePullback r hC hT).obj Ω) h)) =
      eqToHom (congrArg
        (fun r => (dmModulePullback r hX hT).obj ((dmModulePullback σ hC hX).obj Ω)) hf) := by
  subst hf
  unfold dmModulePullbackLower
  exact lowerHom_eqToHom _ _ _ _

/-- Pulling a lowered morphism back along `k` is lowering the morphism pulled back along `k`. -/
theorem dmModulePullbackHom_lower {T' : StackInGroupoids.{u}} (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom T' T) {f f' : StackInGroupoids.Hom T X}
    {u u' : StackInGroupoids.Hom T C} (hu : u = f ≫ₛ σ) (hu' : u' = f' ≫ₛ σ)
    (hku : k ≫ₛ u = (k ≫ₛ f) ≫ₛ σ) (hku' : k ≫ₛ u' = (k ≫ₛ f') ≫ₛ σ)
    {Ω Ω' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (φ : (dmModulePullback u hC hT).obj Ω ⟶ (dmModulePullback u' hC hT).obj Ω') :
    dmModulePullbackHom k hT' hT hX (dmModulePullbackLower hT hX hC σ hu hu' φ) =
      dmModulePullbackLower hT' hX hC σ hku hku' (dmModulePullbackHom k hT' hT hC φ) := by
  subst hu hu'
  unfold dmModulePullbackLower
  exact map_lowerHom _ _ (dmModulePullbackComp k f hT' hT hX) (dmModulePullbackComp k f' hT' hT hX)
    (dmModulePullbackComp k (f ≫ₛ σ) hT' hT hC) (dmModulePullbackComp k (f' ≫ₛ σ) hT' hT hC)
    _ _ _ _ _ _ (dmModulePullbackCongr_def hC hT' hku.symm)
    (dmModulePullbackCongr_def hC hT' hku'.symm)
    (dmModulePullbackComp_assoc k f σ hT' hT hX hC hku.symm Ω)
    (dmModulePullbackComp_assoc k f' σ hT' hT hX hC hku'.symm Ω') φ _ rfl _
    (dmModulePullbackHom_def k hT' hT hX _) _ (dmModulePullbackHom_def k hT' hT hC φ) _ _

/-- The isomorphism `p'^* (σ^* Ω) ≅ a'^* (σ^* Ω)` induced by an isomorphism `p^* Ω ≅ a^* Ω` on `E`
through the comparisons of two squares has, in its two directions, the lowered pull-backs along
`g`. -/
theorem dmModulePullbackSquare_conjugate_eq_lower {D E : StackInGroupoids.{u}}
    (hD : IsDeligneMumford D) (hE : IsDeligneMumford E) (g : StackInGroupoids.Hom D E)
    {p a : StackInGroupoids.Hom E C} {p' a' : StackInGroupoids.Hom D X}
    (hp : g ≫ₛ p = p' ≫ₛ σ) (ha : g ≫ₛ a = a' ≫ₛ σ)
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (θ : (dmModulePullback p hC hE).obj Ω ≅ (dmModulePullback a hC hE).obj Ω)
    (R : (dmModulePullback p' hX hD).obj ((dmModulePullback σ hC hX).obj Ω) ≅
      (dmModulePullback a' hX hD).obj ((dmModulePullback σ hC hX).obj Ω))
    (hR : R = ((dmModulePullbackSquare hD hE hX hC g p p' σ hp).app Ω).symm.trans
      (((dmModulePullback g hE hD).mapIso θ).trans
        ((dmModulePullbackSquare hD hE hX hC g a a' σ ha).app Ω))) :
    R.hom = dmModulePullbackLower hD hX hC σ hp ha (dmModulePullbackHom g hD hE hC θ.hom) ∧
      R.inv = dmModulePullbackLower hD hX hC σ ha hp (dmModulePullbackHom g hD hE hC θ.inv) := by
  unfold dmModulePullbackLower
  exact square_eq_lowerHom (dmModulePullbackComp g p hD hE hC) _
    (dmModulePullbackComp g a hD hE hC) _ _ _ _ _ (dmModulePullbackCongr_def hC hD hp)
    (dmModulePullbackCongr_def hC hD ha) _ _ (dmModulePullbackSquare_def hD hE hX hC g p p' σ hp)
    (dmModulePullbackSquare_def hD hE hX hC g a a' σ ha) θ _
    (dmModulePullbackHom_def g hD hE hC θ.hom) _ (dmModulePullbackHom_def g hD hE hC θ.inv) _ _
    R hR

end

end HodgeAtoms
