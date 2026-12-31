module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The two geometric points of the `ν`-source agree: over the spectrum of an algebraically
closed field, the point obtained from the `N`-chart via `g` and the point obtained from the
`ν`-chart are isomorphic in the fibre of the whole `ν`-source, since both lie over the
common birational-open point of `W` determined by the chart scheme equalities over `V_Z` and
`V_W`. This is the fibre step of
`flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_fiber_iso"]
theorem flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_fiber_iso
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
          (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (UN TN : Scheme.{u}) (aN : TN ⟶ UN)
    (iN : TN ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
    (gN : TN ⟶ (selectedCoarseDenseAffineOpen X Z).2.2.1)
    (tProdN : (schemeStack UN).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} N.nu.left N.birationalOpenMap.left))
    (tOpenN : StackInGroupoids.Hom (schemeStack TN) N.birationalOpen.X)
    (tS_N : StackInGroupoids.Hom (schemeStack TN) N.sourceWhole.W.toStack)
    (hEtOpenN : IsRepresentableWith (HoldsViaSome @Etale) tOpenN)
    (hEtS_N : IsRepresentableWith (HoldsViaSome @Etale) tS_N)
    (hm1N : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aN)).vcomp
          (tProdN.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            N.nu.left N.birationalOpenMap.left))) tOpenN))
    (hm2N : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS_N.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aN)).vcomp
          (tProdN.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            N.nu.left N.birationalOpenMap.left)))))
    (hm3N : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpenN.vcomp (N.birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen X Z).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map gN ≫
          (selectedCoarseDenseAffineOpen X Z).2.2.2.1))))
    (hm4N : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS_N.vcomp (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iN ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1))))
    (Uν Tν : Scheme.{u}) (aν : Tν ⟶ Uν)
    (iν : Tν ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
    (gν : Tν ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1)
    (tProdν : (schemeStack Uν).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left ν.birationalOpenMap.left))
    (tOpenν : StackInGroupoids.Hom (schemeStack Tν) ν.birationalOpen.X)
    (tSν : StackInGroupoids.Hom (schemeStack Tν) ν.sourceWhole.W.toStack)
    (hEtOpenν : IsRepresentableWith (HoldsViaSome @Etale) tOpenν)
    (hEtSν : IsRepresentableWith (HoldsViaSome @Etale) tSν)
    (hm1ν : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aν)).vcomp
          (tProdν.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ν.nu.left ν.birationalOpenMap.left))) tOpenν))
    (hm2ν : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tSν.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aν)).vcomp
          (tProdν.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ν.nu.left ν.birationalOpenMap.left)))))
    (hm3ν : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpenν.vcomp (ν.birationalOpenMap.left.vcomp
          (selectedCoarseDenseAffineOpen Y W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map gν ≫
          (selectedCoarseDenseAffineOpen Y W).2.2.2.1))))
    (hm4ν : Nonempty (Pseudofunctor.StrongTrans.Modification
        (tSν.vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iν ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1))))
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (c0 : (selectedCoarseDenseAffineOpen X Z).1 ⟶ (selectedCoarseDenseAffineOpen Y W).1)
    (hm5 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
        ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)))
    (hm6 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen X Z).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c0.left.hom))
        (fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)))
    (U0 : Scheme.{u})
    (i0 : U0 ⟶ (selectedCoarseDenseAffineOpen X Z).2.2.1)
    (j0 : U0 ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1)
    (heqE : yoneda.map i0 ≫ (selectedCoarseDenseAffineOpen X Z).2.2.2.1 ≫ c0.left.hom =
      yoneda.map j0 ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1)
    (F : Type u) [Field F] [IsAlgClosed F]
    (pN : Spec (CommRingCat.of F) ⟶ TN) (pν : Spec (CommRingCat.of F) ⟶ Tν)
    (p0 : Spec (CommRingCat.of F) ⟶ U0)
    (hZN : pN ≫ gN = p0 ≫ i0) (hWνeq : pν ≫ gν = p0 ≫ j0) :
    Nonempty
      ((((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pN))).vcomp tS_N).vcomp ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left)).app (.mk (Opposite.op (Spec (CommRingCat.of F))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅ (((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pν))).vcomp tSν)).app (.mk (Opposite.op (Spec (CommRingCat.of F))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩) := by
  classical
  obtain ⟨eg⟩ := hg
  obtain ⟨hm1NΓ⟩ := hm1N
  obtain ⟨hm2NΓ⟩ := hm2N
  obtain ⟨hm3NΓ⟩ := hm3N
  obtain ⟨hm1νΓ⟩ := hm1ν
  obtain ⟨hm2νΓ⟩ := hm2ν
  obtain ⟨hm3νΓ⟩ := hm3ν
  obtain ⟨hm5Γ⟩ := hm5
  obtain ⟨hm6Γ⟩ := hm6
  let S : Scheme.{u} := Spec (CommRingCat.of F)
  let b : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (Opposite.op S)
  let idS : (schemeStack S).toSchPseudofunctor.obj b := ⟨⟨𝟙 S⟩⟩
  let xS_N := ((tS_N.app b).toFunctor.obj ⟨⟨pN⟩⟩)
  let xOpenN := ((tOpenN.app b).toFunctor.obj ⟨⟨pN⟩⟩)
  let xProdN := ((tProdN.app b).toFunctor.obj ⟨⟨pN ≫ aN⟩⟩)
  let xS_ν := ((tSν.app b).toFunctor.obj ⟨⟨pν⟩⟩)
  let xOpenν := ((tOpenν.app b).toFunctor.obj ⟨⟨pν⟩⟩)
  let xProdν := ((tProdν.app b).toFunctor.obj ⟨⟨pν ≫ aν⟩⟩)
  let ιS_N := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
  let ιS_ν := (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  let ιZ := (ClosedSubstack.inclusionOver X Z.W).left
  let ιW := (ClosedSubstack.inclusionOver Y W.W).left
  let πZ := (selectedCoarseDenseAffineOpen X Z).2.1.left
  let πW := (selectedCoarseDenseAffineOpen Y W).2.1.left
  -- Step 1: in `Z.W.toStack(S)`, `N.nu(ιS_N(xS_N)) ≅ N.birationalOpenMap(xOpenN)`.
  let e1N : (ιS_N.app b).toFunctor.obj xS_N ≅ xProdN.fst :=
    @asIso _ _ _ _ ((hm2NΓ.app b).toNatTrans.app ⟨⟨pN⟩⟩) ((N.source.X.isGroupoid S).all_isIso _)
  let e2N : (N.nu.left.app b).toFunctor.obj xProdN.fst ≅
      (N.birationalOpenMap.left.app b).toFunctor.obj xProdN.snd :=
    xProdN.iso
  let e3N : xProdN.snd ≅ xOpenN :=
    @asIso _ _ _ _ ((hm1NΓ.app b).toNatTrans.app ⟨⟨pN⟩⟩)
      ((N.birationalOpen.X.isGroupoid S).all_isIso _)
  let eZN : (N.nu.left.app b).toFunctor.obj ((ιS_N.app b).toFunctor.obj xS_N) ≅
      (N.birationalOpenMap.left.app b).toFunctor.obj xOpenN :=
    (N.nu.left.app b).toFunctor.mapIso e1N ≪≫ e2N ≪≫
      (N.birationalOpenMap.left.app b).toFunctor.mapIso e3N
  -- Step 2: lift to `Y.X(S)` using `eg` and `hm5Γ`, then pull back along fully faithful `ιW`.
  let xZ := (N.birationalOpenMap.left.app b).toFunctor.obj xOpenN
  let xN_src := (ιS_N.app b).toFunctor.obj xS_N
  let eg_obj : (ιW.app b).toFunctor.obj
      ((ν.nu.left.app b).toFunctor.obj ((ιS_ν.app b).toFunctor.obj
        ((g.left.app b).toFunctor.obj xN_src))) ≅
      (f.left.app b).toFunctor.obj ((ιZ.app b).toFunctor.obj
        ((N.nu.left.app b).toFunctor.obj xN_src)) :=
    @asIso _ _ _ _ ((eg.hom.as.app b).toNatTrans.app xN_src) ((Y.X.isGroupoid S).all_isIso _)
  let hm5_obj : (ιW.app b).toFunctor.obj ((fZ.left.app b).toFunctor.obj xZ) ≅
      (f.left.app b).toFunctor.obj ((ιZ.app b).toFunctor.obj xZ) :=
    @asIso _ _ _ _ ((hm5Γ.app b).toNatTrans.app xZ) ((Y.X.isGroupoid S).all_isIso _)
  let eY : (ιW.app b).toFunctor.obj
      ((ν.nu.left.app b).toFunctor.obj ((ιS_ν.app b).toFunctor.obj
        ((g.left.app b).toFunctor.obj xN_src))) ≅
      (ιW.app b).toFunctor.obj ((fZ.left.app b).toFunctor.obj xZ) :=
    eg_obj ≪≫ (f.left.app b).toFunctor.mapIso ((ιZ.app b).toFunctor.mapIso eZN) ≪≫ hm5_obj.symm
  let ffW := closedSubstack_inclusionOver_fullyFaithful Y W.W (Opposite.op S)
  let e_left : (ν.nu.left.app b).toFunctor.obj ((ιS_ν.app b).toFunctor.obj
      ((g.left.app b).toFunctor.obj xN_src)) ≅
      (fZ.left.app b).toFunctor.obj xZ :=
    ffW.preimageIso eY
  -- Step 3: coarse equality in `M_W(S)` between `fZ(xZ)` and `ν.birationalOpenMap(xOpenν)`.
  have ptEqOfHom : ∀ {P : Scheme.{u}ᵒᵖ ⥤ Type u}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj b}, (x ⟶ y) → pt P x = pt P y :=
    fun h => CategoryTheory.Discrete.eq_of_hom h
  have hc1 : pt _ ((πW.app b).toFunctor.obj ((fZ.left.app b).toFunctor.obj xZ)) =
      c0.left.hom.app (Opposite.op S) (pt _ ((πZ.app b).toFunctor.obj xZ)) :=
    (ptEqOfHom ((hm6Γ.app b).toNatTrans.app xZ)).symm
  have hc2 : pt _ ((πZ.app b).toFunctor.obj xZ) =
      (selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (pN ≫ gN) := by
    have := ptEqOfHom ((hm3NΓ.app b).toNatTrans.app ⟨⟨pN⟩⟩)
    exact this
  have hc3 : (selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (pN ≫ gN) =
      (selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (p0 ≫ i0) := by
    rw [hZN]
  have hc4 : c0.left.hom.app (Opposite.op S)
        ((selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (p0 ≫ i0)) =
      (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (p0 ≫ j0) := by
    have := congrArg (fun (η : yoneda.obj U0 ⟶ (selectedCoarseDenseAffineOpen Y W).1.left.obj) =>
      η.app (Opposite.op S) p0) heqE
    simpa using this
  have hc5 : (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (p0 ≫ j0) =
      (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (pν ≫ gν) := by
    rw [hWνeq]
  have hc6 : (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (pν ≫ gν) =
      pt _ ((πW.app b).toFunctor.obj ((ν.birationalOpenMap.left.app b).toFunctor.obj xOpenν)) :=
    (ptEqOfHom ((hm3νΓ.app b).toNatTrans.app ⟨⟨pν⟩⟩)).symm
  have hptW : pt _ ((πW.app b).toFunctor.obj ((fZ.left.app b).toFunctor.obj xZ)) =
      pt _ ((πW.app b).toFunctor.obj ((ν.birationalOpenMap.left.app b).toFunctor.obj xOpenν)) := by
    calc pt _ ((πW.app b).toFunctor.obj ((fZ.left.app b).toFunctor.obj xZ))
        = c0.left.hom.app (Opposite.op S) (pt _ ((πZ.app b).toFunctor.obj xZ)) := hc1
      _ = c0.left.hom.app (Opposite.op S)
            ((selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (pN ≫ gN)) :=
          congrArg _ hc2
      _ = c0.left.hom.app (Opposite.op S)
            ((selectedCoarseDenseAffineOpen X Z).2.2.2.1.app (Opposite.op S) (p0 ≫ i0)) :=
          congrArg _ hc3
      _ = (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (p0 ≫ j0) := hc4
      _ = (selectedCoarseDenseAffineOpen Y W).2.2.2.1.app (Opposite.op S) (pν ≫ gν) := hc5
      _ = pt _ ((πW.app b).toFunctor.obj ((ν.birationalOpenMap.left.app b).toFunctor.obj xOpenν)) :=
          hc6
  -- Step 4: since `F` is algebraically closed, geometric-point bijectivity gives an iso in `W`.
  have hgeomW : IsGeometricPointBijection W.W.toStack
      (selectedCoarseDenseAffineOpen Y W).1.left πW :=
    (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.1.2
  obtain ⟨e_mid⟩ := hgeomW.nonempty_iso_obj F hptW
  -- Step 5: assemble two objects of `ν.source ×_W ν.birationalOpen` over `S` with iso `snd`.
  let y1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).obj b :=
    { fst := (ιS_ν.app b).toFunctor.obj ((g.left.app b).toFunctor.obj xN_src)
      snd := xOpenν
      iso := e_left ≪≫ e_mid }
  let y2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).obj b :=
    xProdν
  let esnd : xProdν.snd ≅ xOpenν :=
    @asIso _ _ _ _ ((hm1νΓ.app b).toNatTrans.app ⟨⟨pν⟩⟩)
      ((ν.birationalOpen.X.isGroupoid S).all_isIso _)
  let hSndEquiv :
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).app b).toFunctor).IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp ν.birationalProjectionEquivalence S
  let e12 : y1 ≅ y2 :=
    (@CategoryTheory.Functor.asEquivalence _ _ _ _
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).app b).toFunctor)
      hSndEquiv).fullyFaithfulFunctor.preimageIso esnd.symm
  -- Step 6: project to `ν.source(S)`, compose with `hm2ν`, pull back along `ιS_ν`.
  let eSrc1 : (ιS_ν.app b).toFunctor.obj ((g.left.app b).toFunctor.obj xN_src) ≅ xProdν.fst :=
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).app b).toFunctor.mapIso e12
  let eSrc2 : (ιS_ν.app b).toFunctor.obj xS_ν ≅ xProdν.fst :=
    @asIso _ _ _ _ ((hm2νΓ.app b).toNatTrans.app ⟨⟨pν⟩⟩) ((ν.source.X.isGroupoid S).all_isIso _)
  let ffSν := closedSubstack_inclusionOver_fullyFaithful ν.source ν.sourceWhole.W (Opposite.op S)
  exact ⟨ffSν.preimageIso (eSrc1 ≪≫ eSrc2.symm)⟩

end HodgeAtoms.Stack
