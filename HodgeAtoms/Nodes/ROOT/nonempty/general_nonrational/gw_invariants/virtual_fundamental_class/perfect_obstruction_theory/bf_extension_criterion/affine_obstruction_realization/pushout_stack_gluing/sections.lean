module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.prelim
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Stacks.ThickeningPushoutEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Representability

import StacksFrontier.Deformation.Artin.RimSchlessinger.ArrowGluing

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Stacks.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

public noncomputable section

open StacksBridge

theorem base_of_bigFppfLift {B : BigFppfSite.{u}} {T : Scheme.{u}} {hT : B.Contains T}
    {D : StackOver T} {x y : ToBigFppfObj B T hT D}
    (k : x.base ⟶ y.base) (r : x ⟶ y)
    [h : (toBigFppfProj B T hT D).IsHomLift k r] : r.base = k := by
  have w := IsHomLift.fac' (toBigFppfProj B T hT D) k r
  rw [toBigFppfProj_map] at w
  exact (cancel_mono (eqToHom (toBigFppfProj_obj B T hT D y).symm)).mp
    ((cancel_epi (eqToHom (toBigFppfProj_obj B T hT D x))).mp w)

theorem bigFppfHom_fiber_eq {B : BigFppfSite.{u}} {T : Scheme.{u}} {hT : B.Contains T}
    {D : StackOver T} {x y : ToBigFppfObj B T hT D}
    {f g : ToBigFppfHom x y} (w : f.base = g.base) :
    f = g ↔ f.fiber ≫ eqToHom (by rw [w]) = g.fiber := by
  constructor
  · rintro rfl
    simp
  · intro h
    exact (ToBigFppfHom.ext (a := x) (b := y) (f := g) (g := f) w.symm h.symm).symm

theorem thickening_pushout_sections {X X' Z P : Scheme.{u}} [IsAffine X] [IsAffine X'] [IsAffine Z] [IsAffine P]
    (i : X ⟶ X') (f : X ⟶ Z)
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (a : X' ⟶ P) (b : Z ⟶ P) (hP : IsPushout i f a b)
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)

    (x : S.toSchPseudofunctor.obj ⟨op X⟩)
    (z : S.toSchPseudofunctor.obj ⟨op Z⟩)
    (y : S.toSchPseudofunctor.obj ⟨op X'⟩)
    (uZ : x ⟶ (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)
    (uY : x ⟶ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y) :
    let compatible := fun (t : S.toSchPseudofunctor.obj ⟨op P⟩)
        (r : z ⟶ (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj t)
        (s : y ⟶ (S.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj t) =>
      (uZ ≫ (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.map r ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp b.op.toLoc f.op.toLoc)).inv.app t) ≫
        eqToHom (congrArg (fun k : X ⟶ P =>
          (S.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj t) hP.w.symm) =
      uY ≫ (S.toSchPseudofunctor.map i.op.toLoc).toFunctor.map s ≫
        (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapComp a.op.toLoc i.op.toLoc)).inv.app t
    ∃ t r s, compatible t r s ∧ ∀ t' r' s', compatible t' r' s' → Nonempty (t ≅ t') := by
  intro compatible
  classical
  let S0 : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  obtain ⟨A⟩ := hS.nonempty_smoothAtlas
  obtain ⟨R, -⟩ := (hS.diagonal A.U A.map).2.2 A.U A.map
  obtain ⟨πU, πa, πatlas⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨πU, πa, πatlas⟩
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing (S₀ := ({S0, X, X', Z, P, A.U, π.U} : Set Scheme.{u}))
  have hS0 : B.Contains S0 := hB S0 (by simp)
  have hX : B.Contains X := hB X (by simp)
  have hX' : B.Contains X' := hB X' (by simp)
  have hZ : B.Contains Z := hB Z (by simp)
  have hPmem : B.Contains P := hB P (by simp)
  have hAU : B.Contains A.U := hB A.U (by simp)
  have hπU : B.Contains π.U := hB π.U (by simp)
  let 𝒳 := stackOverTerminal S
  have hA : ∃ (A' : SmoothAtlas S.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), B.Contains A'.U ∧ B.Contains π'.U :=
    ⟨A, R, π, hAU, hπU⟩
  have h𝒵0 : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, u} B S0 hS0
      (StacksBridge.toCatFiberedInGroupoids B S0 hS0 𝒳).val :=
    StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S0 hS0 𝒳 hS hA
  let 𝒵 : CategoryTheory.BasedCategory (BigFppfOver B S0 hS0) :=
    { obj := StacksBridge.ToBigFppfObj B S0 hS0 𝒳
      p := StacksBridge.toBigFppfProj B S0 hS0 𝒳 }
  have h𝒵 : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, u} B S0 hS0 𝒵 := by
    have h := h𝒵0
    rw [StacksBridge.toCatFiberedInGroupoids_val B S0 hS0 𝒳] at h
    simpa only [𝒵] using h
  let p := StacksBridge.toBigFppfProj B S0 hS0 𝒳
  let : p.IsFibered := (Classical.choose h𝒵).isFibered
  let c := Stacks.CategoryTheory.Functor.chosenPullbacks p
  let Xb := BigFppfOver.mk B S0 hS0 hX (specULiftZIsTerminal.from X)
  let X'b := BigFppfOver.mk B S0 hS0 hX' (specULiftZIsTerminal.from X')
  let Zb := BigFppfOver.mk B S0 hS0 hZ (specULiftZIsTerminal.from Z)
  let Pb := BigFppfOver.mk B S0 hS0 hPmem (specULiftZIsTerminal.from P)
  let ib : Xb ⟶ X'b :=
    BigFppfOver.homMk B S0 hS0 hX' (specULiftZIsTerminal.from X') i
      (specULiftZIsTerminal.hom_ext _ _)
  let fb : Xb ⟶ Zb :=
    BigFppfOver.homMk B S0 hS0 hZ (specULiftZIsTerminal.from Z) f
      (specULiftZIsTerminal.hom_ext _ _)
  let ab : X'b ⟶ Pb :=
    BigFppfOver.homMk B S0 hS0 hPmem (specULiftZIsTerminal.from P) a
      (specULiftZIsTerminal.hom_ext _ _)
  let bb : Zb ⟶ Pb :=
    BigFppfOver.homMk B S0 hS0 hPmem (specULiftZIsTerminal.from P) b
      (specULiftZIsTerminal.hom_ext _ _)
  have wb : ib ≫ ab = fb ≫ bb := by
    refine BigFppfOver.map_toScheme_injective B S0 hS0 ?_
    simp only [Functor.map_comp]
    exact hP.w
  have hi_b : Stacks.Thickenings.IsThickening ((BigFppfOver.toScheme B S0 hS0).map ib) := by
    have hmap : (BigFppfOver.toScheme B S0 hS0).map ib = i :=
      BigFppfOver.toScheme_map_homMk B S0 hS0 (Y := X') hX' (specULiftZIsTerminal.from X')
        (T := Xb) i (specULiftZIsTerminal.hom_ext _ _)
    rw [hmap]
    have hfirst : Stacks.Thickenings.IsFirstOrderThickening i :=
      ⟨hi.1, by simpa using hi.2⟩
    exact Stacks.Thickenings.IsFirstOrderThickening.isThickening hfirst
  have hf_b : AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S0 hS0).map fb) := by
    have hmap : (BigFppfOver.toScheme B S0 hS0).map fb = f :=
      BigFppfOver.toScheme_map_homMk B S0 hS0 (Y := Z) hZ (specULiftZIsTerminal.from Z)
        (T := Xb) f (specULiftZIsTerminal.hom_ext _ _)
    rw [hmap]
    exact AlgebraicGeometry.isAffineHom_of_isAffine f
  have hsq : CategoryTheory.IsPushout ((BigFppfOver.toScheme B S0 hS0).map ib)
      ((BigFppfOver.toScheme B S0 hS0).map fb)
      ((BigFppfOver.toScheme B S0 hS0).map ab)
      ((BigFppfOver.toScheme B S0 hS0).map bb) := by
    show CategoryTheory.IsPushout i f a b
    exact hP
  have : AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S0 hS0).map fb) := hf_b
  have hEquiv := Stacks.AlgebraicGeometry.Stack.ThickeningPushout.fiberSquareComparison_isEquivalence.{u}
      𝒵 h𝒵 ib fb ab bb wb hi_b hsq
  have hEss : (Stacks.Deformation.Artin.fiberSquareComparison p c fb ib bb ab wb.symm).EssSurj := by
    simpa only [𝒵, p, c] using hEquiv.essSurj

  have hFull : (Stacks.Deformation.Artin.fiberSquareComparison p c fb ib bb ab wb.symm).Full := by
    simpa only [𝒵, p, c] using hEquiv.full
  let obj := fun (V : BigFppfOver B S0 hS0) (v : S.toSchPseudofunctor.obj ⟨op V.left.obj⟩) =>
    (⟨⟨V, v⟩, (stackOverTerminal_str S v).trans (specULiftZIsTerminal.hom_ext _ _)⟩ :
      ToBigFppfObj B S0 hS0 𝒳)
  let l : obj Xb x ⟶ obj Zb z := ⟨fb, uZ⟩
  let m : obj Xb x ⟶ obj X'b y := ⟨ib, uY⟩
  have hl : p.IsHomLift fb l :=
    toBigFppfProj_isHomLift_of B S0 hS0 l fb rfl rfl (by simp [l])
  have hm : p.IsHomLift ib m :=
    toBigFppfProj_isHomLift_of B S0 hS0 m ib rfl rfl (by simp [m])
  have hp := toBigFppfProj_isFiberedInGroupoids B S0 hS0 𝒳
  have compat : ∀ (t : S.toSchPseudofunctor.obj ⟨op P⟩)
      (r : z ⟶ (S.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj t)
      (s : y ⟶ (S.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj t),
      l ≫ (⟨bb, r⟩ : ToBigFppfHom (obj Zb z) (obj Pb t)) =
        m ≫ (⟨ab, s⟩ : ToBigFppfHom (obj X'b y) (obj Pb t)) ↔ compatible t r s := by
    intro t r s
    rw [← toBigFppfHom_comp_fiber B S0 hS0 l, ← toBigFppfHom_comp_fiber B S0 hS0 m]
    exact bigFppfHom_fiber_eq (x := obj Xb x) (y := obj Pb t) wb.symm
  obtain ⟨⟨⟨V,t⟩,ht⟩, hv, r, s, hr, hs, hw⟩ :=
    Stacks.Deformation.Artin.exists_glued_object_of_fiberSquareComparison_essSurj
      p hp c fb ib bb ab wb.symm (toBigFppfProj_obj B S0 hS0 𝒳 (obj Zb z))
        (toBigFppfProj_obj B S0 hS0 𝒳 (obj X'b y)) l m
  have he : V = Pb := (toBigFppfProj_obj B S0 hS0 𝒳 ⟨⟨V,t⟩,ht⟩).symm.trans hv
  subst V
  obtain ⟨rb,r⟩ := r
  obtain ⟨sb,s⟩ := s
  have er : rb = bb := base_of_bigFppfLift (x := obj Zb z) (y := obj Pb t) bb (⟨rb,r⟩ : ToBigFppfHom (obj Zb z) (obj Pb t))
  have es : sb = ab := base_of_bigFppfLift (x := obj X'b y) (y := obj Pb t) ab (⟨sb,s⟩ : ToBigFppfHom (obj X'b y) (obj Pb t))
  subst rb
  subst sb
  refine ⟨t, r, s, (compat t r s).mp hw, ?_⟩
  intro t' r' s' hw'
  let R : obj Zb z ⟶ obj Pb t' := ⟨bb,r'⟩
  let A' : obj X'b y ⟶ obj Pb t' := ⟨ab,s'⟩
  let g : Pb ⟶ p.obj (obj Pb t') := eqToHom (toBigFppfProj_obj B S0 hS0 𝒳 (obj Pb t')).symm
  have hR : p.IsHomLift (bb ≫ g) R :=
    toBigFppfProj_isHomLift_of B S0 hS0 R _ rfl
      (toBigFppfProj_obj B S0 hS0 𝒳 (obj Pb t')).symm (by simp [g, R])
  have hA' : p.IsHomLift (ab ≫ g) A' :=
    toBigFppfProj_isHomLift_of B S0 hS0 A' _ rfl
      (toBigFppfProj_obj B S0 hS0 𝒳 (obj Pb t')).symm (by simp [g, A'])
  obtain ⟨β,hβ,-,-⟩ := Stacks.Deformation.Artin.exists_glued_arrow_of_fiberSquareComparison_full
    p hp c fb ib bb ab wb.symm hv g
    (⟨bb,r⟩ : ToBigFppfHom (obj Zb z) (obj Pb t))
    (⟨ab,s⟩ : ToBigFppfHom (obj X'b y) (obj Pb t)) l m hw R A' ((compat t' r' s').mpr hw')
  have hb : p.IsHomLift (𝟙 Pb) β := by
    refine IsHomLift.of_fac' p _ β hv (toBigFppfProj_obj B S0 hS0 𝒳 (obj Pb t')) ?_
    rw [IsHomLift.fac' p g β]
    simp [g]
  obtain ⟨k,v⟩ := β
  have ek : k = 𝟙 Pb := base_of_bigFppfLift (x := obj Pb t) (y := obj Pb t') (𝟙 Pb)
    (⟨k,v⟩ : ToBigFppfHom (obj Pb t) (obj Pb t'))
  subst k
  let w : t ⟶ t' := v ≫ (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapId ⟨op P⟩)).hom.app t'
  have := S.isGroupoid P
  exact ⟨@asIso _ _ _ _ w (IsGroupoid.all_isIso w)⟩

end
end HodgeAtoms.Stack
