module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- A morphism out of the structure sheaf of a scheme is determined by the image of `1` on the
whole space. -/
theorem unitHom_ext_top {X : Scheme.{0}} {M : X.Modules}
    (f g : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (h : (Scheme.Modules.Hom.app f ⊤) (1 : Γ(X, ⊤)) =
      (Scheme.Modules.Hom.app g ⊤) (1 : Γ(X, ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  refine Subtype.ext (funext fun U => ?_)
  have hf := PresheafOfModules.sections_property (M.unitHomEquiv f)
    (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hg := PresheafOfModules.sections_property (M.unitHomEquiv g)
    (homOfLE (le_top : U.unop ≤ ⊤)).op
  have htop : (M.unitHomEquiv f).val (op ⊤) = (M.unitHomEquiv g).val (op ⊤) := by
    exact h
  exact hf.symm.trans ((congrArg _ htop).trans hg)

/-- A frame of `π_* M` pulled back along a commutative square whose base change map is
invertible on `M`, and carried along an isomorphism `k^* M ≅ N`. -/
def pulledFrame {C S C' S' : Scheme.{0}} {π : C ⟶ S} {π' : C' ⟶ S'} {g : S' ⟶ S}
    {k : C' ⟶ C} (sq : CommSq k π' π g) {M : C.Modules} {N : C'.Modules}
    (θ : (Scheme.Modules.pullback k).obj M ≅ N) {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := S.ringCatSheaf) I ≅ (Scheme.Modules.pushforward π).obj M)
    (hbc : IsIso ((Scheme.Modules.pushforwardBaseChange sq).app M)) :
    SheafOfModules.free (R := S'.ringCatSheaf) I ≅ (Scheme.Modules.pushforward π').obj N :=
  haveI := hbc
  (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).symm ≪≫
    (Scheme.Modules.pullback g).mapIso φ ≪≫
    @asIso _ _ _ _ ((Scheme.Modules.pushforwardBaseChange sq).app M) hbc ≪≫
    (Scheme.Modules.pushforward π').mapIso θ

/-- The pulled back frame sends a basis section to the image of the pulled back basis section of
the original frame. -/
theorem pulledFrame_app_freeBasis {C S C' S' : Scheme.{0}} {π : C ⟶ S} {π' : C' ⟶ S'}
    {g : S' ⟶ S} {k : C' ⟶ C} (sq : CommSq k π' π g) {M : C.Modules} {N : C'.Modules}
    (θ : (Scheme.Modules.pullback k).obj M ≅ N) {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := S.ringCatSheaf) I ≅ (Scheme.Modules.pushforward π).obj M)
    (hbc : IsIso ((Scheme.Modules.pushforwardBaseChange sq).app M)) (i : I) :
    (Scheme.Modules.Hom.app (X := S') (pulledFrame sq θ φ hbc).hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S'.sheaf) I (op ⊤) i) =
      (Scheme.Modules.Hom.app (X := C') θ.hom ⊤)
        (k.pullbackSectionsLE M ⊤ ⊤ le_rfl
          ((Scheme.Modules.Hom.app (X := S) φ.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i))) := by
  set x : Γ((Scheme.Modules.pushforward π).obj M, ⊤) :=
    (Scheme.Modules.Hom.app (X := S) φ.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i) with hx
  have h1 := pullbackObjFreeIso_inv_app_freeBasis g (I := I) i
  have h2 : ((Scheme.Modules.pullback g).map φ.hom).app ⊤
      (g.pullbackSections (SheafOfModules.free (R := S.ringCatSheaf) I) ⊤
        (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i)) =
      g.pullbackSectionsLE ((Scheme.Modules.pushforward π).obj M) ⊤ ⊤ le_rfl x :=
    (g.pullbackSections_naturality _ ⊤ φ.hom _).trans
      (Scheme.Hom.pullbackSectionsLE_top g _ x).symm
  have h3 := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE sq M ⊤ ⊤ le_rfl x
  change (Scheme.Modules.Hom.app (X := C') θ.hom ⊤)
    (((Scheme.Modules.pushforwardBaseChange sq).app M).app ⊤
      (((Scheme.Modules.pullback g).map φ.hom).app ⊤
        ((Scheme.Modules.Hom.app (X := S')
          (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).inv ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S'.sheaf) I (op ⊤) i)))) = _
  rw [h1, h2]
  erw [h3]
  rfl

/-- The pulled back frame is compatible with the original frame: the adjoint of the pulled back
frame is the original frame followed by pullback of sections and the comparison isomorphism. -/
theorem pulledFrame_compat {C S C' S' : Scheme.{0}} {π : C ⟶ S} {π' : C' ⟶ S'}
    {g : S' ⟶ S} {k : C' ⟶ C} (sq : CommSq k π' π g) {M : C.Modules} {N : C'.Modules}
    (θ : (Scheme.Modules.pullback k).obj M ≅ N) {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := S.ringCatSheaf) I ≅ (Scheme.Modules.pushforward π).obj M)
    (hbc : IsIso ((Scheme.Modules.pushforwardBaseChange sq).app M)) (i : I) :
    SheafOfModules.ιFree (R := S.ringCatSheaf) i ≫ φ.hom ≫
      (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app M ≫
          (Scheme.Modules.pushforward k).map θ.hom) ≫
      (Scheme.Modules.pushforwardComp k π).hom.app N ≫
      (Scheme.Modules.pushforwardCongr sq.w).hom.app N ≫
      (Scheme.Modules.pushforwardComp π' g).inv.app N =
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward g).map
        (SheafOfModules.ιFree (R := S'.ringCatSheaf) i ≫ (pulledFrame sq θ φ hbc).hom) := by
  refine unitHom_ext_top _ _ ?_
  have hL : (Scheme.Modules.Hom.app (X := S) (SheafOfModules.ιFree (R := S.ringCatSheaf) i) ⊤)
      (1 : Γ(S, ⊤)) = TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i :=
    (TauCeti.SheafOfModules.freeBasis_apply (R := S.sheaf) I (op ⊤) i).symm
  have hR : (Scheme.Modules.Hom.app (X := S') (SheafOfModules.ιFree (R := S'.ringCatSheaf) i) ⊤)
      (1 : Γ(S', ⊤)) = TauCeti.SheafOfModules.freeBasis (R := S'.sheaf) I (op ⊤) i :=
    (TauCeti.SheafOfModules.freeBasis_apply (R := S'.sheaf) I (op ⊤) i).symm
  have h1 : (Scheme.Modules.Hom.app (X := S)
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ⊤) (1 : Γ(S, ⊤)) =
      (1 : Γ(S', ⊤)) := by
    refine (SheafOfModules.unitToPushforwardObjUnit_val_app_apply
      g.toRingCatSheafHom (1 : Γ(S, ⊤))).trans ?_
    exact map_one (g.toRingCatSheafHom.hom.app (op ⊤)).hom
  have h2 := pulledFrame_app_freeBasis sq θ φ hbc i
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · refine Eq.trans ?_ (congrArg (fun z => (Scheme.Modules.Hom.app (X := C') θ.hom ⊤)
      (k.pullbackSectionsLE M ⊤ ⊤ le_rfl ((Scheme.Modules.Hom.app (X := S) φ.hom ⊤) z))) hL)
    erw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply]
    have key : ∀ z : Γ(N, ⊤),
        (Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardCongr sq.w).hom.app N) ⊤) z = z := by
      intro z
      rw [Scheme.Modules.pushforwardCongr_hom_app_app]
      change (N.presheaf.map (𝟙 (op (⊤ : C'.Opens)))) z = z
      rw [N.presheaf.map_id]
      rfl
    exact key _
  · exact (congrArg (fun z =>
        (Scheme.Modules.Hom.app (X := S') (pulledFrame sq θ φ hbc).hom ⊤) z) hR.symm).trans
      (congrArg (fun z => (Scheme.Modules.Hom.app (X := S') (pulledFrame sq θ φ hbc).hom ⊤)
        ((Scheme.Modules.Hom.app (X := S') (SheafOfModules.ιFree (R := S'.ringCatSheaf) i) ⊤) z))
        h1.symm)

/-- A frame of `π_* G` reindexed by a bijection and carried along an isomorphism `G ≅ A`. -/
def reindexedFrame {X S : Scheme.{0}} (π : X ⟶ S) {G A : X.Modules} {I J : Type}
    (e : I ≃ J)
    (φ : SheafOfModules.free (R := S.ringCatSheaf) J ≅ (Scheme.Modules.pushforward π).obj G)
    (θ : G ≅ A) :
    SheafOfModules.free (R := S.ringCatSheaf) I ≅ (Scheme.Modules.pushforward π).obj A :=
  (SheafOfModules.freeFunctor (R := S.ringCatSheaf)).mapIso e.toIso ≪≫ φ ≪≫
    (Scheme.Modules.pushforward π).mapIso θ

/-- The basis sections of a reindexed frame. -/
theorem reindexedFrame_app_freeBasis {X S : Scheme.{0}} (π : X ⟶ S) {G A : X.Modules}
    {I J : Type} [Finite I] [Finite J] (e : I ≃ J)
    (φ : SheafOfModules.free (R := S.ringCatSheaf) J ≅ (Scheme.Modules.pushforward π).obj G)
    (θ : G ≅ A) (i : I) :
    (Scheme.Modules.Hom.app (X := S) (reindexedFrame π e φ θ).hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i) =
      (Scheme.Modules.Hom.app (X := X) θ.hom ⊤)
        ((Scheme.Modules.Hom.app (X := S) φ.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) J (op ⊤) (e i))) := by
  have h1 : (Scheme.Modules.Hom.app (X := S)
      ((SheafOfModules.freeFunctor (R := S.ringCatSheaf)).mapIso e.toIso).hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i) =
      TauCeti.SheafOfModules.freeBasis (R := S.sheaf) J (op ⊤) (e i) :=
    by
    rw [Functor.mapIso_hom, SheafOfModules.freeFunctor_map]
    exact freeMap_app_freeBasis (X := S) e i
  exact congrArg (fun z => θ.hom.app ⊤ ((Scheme.Modules.Hom.app (X := S) φ.hom ⊤) z)) h1

end HodgeAtoms.HilbertGraph
