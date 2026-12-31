module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.GuitartExact.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.sheafExchangeOfExactSquare

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

/-- Exchange across an exact square, with the value of its inverse on unit points: the unit of
the lower inverse image goes to the unit of the upper one restricted along the square. -/
theorem sheafExchangeOfExactSquare_value
    {C D E F : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (M : GrothendieckTopology E) (N : GrothendieckTopology F)
    {P : C ⥤ D} {I : C ⥤ E} {U : D ⥤ F} {T : E ⥤ F}
    [P.IsContinuous J K] [T.IsContinuous M N]
    [I.IsContinuous J M] [U.IsContinuous K N]
    [I.IsCocontinuous J M] [U.IsCocontinuous K N]
    (s : TwoSquare P I U T) [s.GuitartExact]
    {L : Sheaf M (Type w) ⥤ Sheaf N (Type w)}
    {L' : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    (a : L ⊣ T.sheafPushforwardContinuous (Type w) M N)
    (b : L' ⊣ P.sheafPushforwardContinuous (Type w) J K) :
    ∃ e : L ⋙ U.sheafPushforwardContinuous (Type w) K N ≅
        I.sheafPushforwardContinuous (Type w) J M ⋙ L',
      ∀ (A : Sheaf M (Type w)) (V : C) (x : A.obj.obj (op (I.obj V))),
        (e.inv.app A).hom.app (op (P.obj V))
            ((b.unit.app ((I.sheafPushforwardContinuous (Type w) J M).obj A)).hom.app (op V) x) =
          (L.obj A).obj.map (s.app V).op ((a.unit.app A).hom.app (op (I.obj V)) x) := by
  let RU := U.sheafPushforwardContinuous (Type w) K N
  let RI := I.sheafPushforwardContinuous (Type w) J M
  let RP := P.sheafPushforwardContinuous (Type w) J K
  let g0 : ∀ A : Sheaf M (Type w), RI.obj A ⟶ RP.obj (RU.obj (L.obj A)) := fun A =>
    ⟨Functor.whiskerLeft I.op (a.unit.app A).hom ≫
      Functor.whiskerRight (NatTrans.op (show P ⋙ U ⟶ I ⋙ T from s)) (L.obj A).obj⟩
  have g0_app : ∀ (A : Sheaf M (Type w)) (V : C) (x : A.obj.obj (op (I.obj V))),
      (g0 A).hom.app (op V) x =
        (L.obj A).obj.map (s.app V).op ((a.unit.app A).hom.app (op (I.obj V)) x) :=
    fun _ _ _ => rfl
  let g : ∀ A : Sheaf M (Type w), L'.obj (RI.obj A) ⟶ RU.obj (L.obj A) := fun A =>
    (b.homEquiv _ _).symm (g0 A)
  have hg0 : ∀ A, b.homEquiv _ _ (g A) = g0 A := fun A => Equiv.apply_symm_apply _ _
  have hiso : ∀ A, IsIso (g A) := by
    intro A
    obtain ⟨e, he⟩ := sheafExchangeOfExactSquare J K M N s a b
      (A := A) (B := L.obj A) (H := RU.obj (L.obj A)) (𝟙 _) (g A) (𝟙 _) (fun V x => by
        rw [Adjunction.homEquiv_id, hg0 A]
        rfl)
    have h1 : e.hom.app A ≫ g A = 𝟙 _ := by
      exact he.trans ((Category.comp_id _).trans
        ((U.sheafPushforwardContinuous (Type w) K N).map_id _))
    have h2 : g A = e.inv.app A := by
      have h3 := congrArg (fun k => e.inv.app A ≫ k) h1
      simpa using h3
    rw [h2]
    infer_instance
  have gnat : ∀ {A A' : Sheaf M (Type w)} (f : A ⟶ A'),
      (RI ⋙ L').map f ≫ g A' = g A ≫ (L ⋙ RU).map f := by
    intro A A' f
    apply (b.homEquiv _ _).injective
    rw [Functor.comp_map, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right, hg0, hg0]
    apply Sheaf.hom_ext
    ext V x
    have h1 : (a.unit.app A').hom.app (op (I.obj V.unop)) (f.hom.app (op (I.obj V.unop)) x) =
        (L.map f).hom.app (op (T.obj (I.obj V.unop)))
          ((a.unit.app A).hom.app (op (I.obj V.unop)) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun k => k.hom) (a.unit.naturality f)) (op (I.obj V.unop))) x
    change (g0 A').hom.app (op V.unop) (f.hom.app (op (I.obj V.unop)) x) =
      (L.map f).hom.app (op (U.obj (P.obj V.unop))) ((g0 A).hom.app (op V.unop) x)
    rw [g0_app, h1]
    exact (NatTrans.naturality_apply (L.map f).hom (s.app V.unop).op _).symm
  have := hiso
  let e' : RI ⋙ L' ≅ L ⋙ RU := NatIso.ofComponents (fun A => asIso (g A)) gnat
  refine ⟨e'.symm, fun A V x => ?_⟩
  have h := congrArg (fun k => k.hom.app (op V) x) (b.homEquiv_unit (f := g A))
  rw [hg0] at h
  exact h.symm

end HodgeAtoms.Stack
