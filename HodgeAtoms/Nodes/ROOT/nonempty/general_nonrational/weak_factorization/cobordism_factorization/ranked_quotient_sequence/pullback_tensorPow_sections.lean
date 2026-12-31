module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.pullback_sections_le_delta_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.section_algebra_base_change.tensor_pow_monoidal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- The pullback of the unit section under the unit comparison of pullback is the unit. -/
@[blueprint "HodgeAtoms.pullback_η_app_pullbackSectionsLE_one"]
theorem pullback_η_app_pullbackSectionsLE_one {X Y : Scheme.{0}} (g : X ⟶ Y) (U : Y.Opens)
    (V : X.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    (Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)).app V
        (g.pullbackSectionsLE (𝟙_ Y.Modules) U V hV (1 : Γ(Y, U))) = (1 : Γ(X, V)) := by
  have h1 : (Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)).app (g ⁻¹ᵁ U)
      (g.pullbackSections (𝟙_ Y.Modules) U (1 : Γ(Y, U))) = (1 : Γ(X, g ⁻¹ᵁ U)) := by
    rw [Scheme.Modules.pullback_η]
    have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom g
    rw [Adjunction.homEquiv_unit] at h
    refine (congrArg _ (Scheme.Hom.pullbackSections_apply ..)).trans ?_
    refine (congr($(h).val.app (Opposite.op U) (1 : Γ(Y, U)))).trans ?_
    exact map_one (g.app U).hom
  have h1' : (Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)).app (g ⁻¹ᵁ U)
      (g.pullbackSectionsLE (𝟙_ Y.Modules) U (g ⁻¹ᵁ U) le_rfl (1 : Γ(Y, U))) =
        (1 : Γ(X, g ⁻¹ᵁ U)) :=
    (congrArg _ (Scheme.Hom.pullbackSectionsLE_self g (𝟙_ Y.Modules) U (1 : Γ(Y, U)))).trans h1
  refine (congrArg ((Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)).app V)
    (Scheme.Hom.presheaf_map_pullbackSectionsLE g (𝟙_ Y.Modules) U (g ⁻¹ᵁ U) le_rfl
      (homOfLE hV) (1 : Γ(Y, U))).symm).trans ?_
  refine (Scheme.Modules.Hom.naturality_apply
    (Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)) (homOfLE hV) _).trans ?_
  exact (congrArg _ h1').trans (map_one (X.presheaf.map (homOfLE hV).op).hom)

/-- Pulling back a product of two sections and then applying a map on the second factor gives the
pullback of the first section times the image of the pullback of the second. -/
@[blueprint "HodgeAtoms.delta_whiskerLeft_app_pullbackSectionsLE_tmulRight"]
theorem delta_whiskerLeft_app_pullbackSectionsLE_tmulRight {X Y : Scheme.{0}} (g : X ⟶ Y)
    (M N : Y.Modules) (U : Y.Opens) (V : X.Opens) (hV : V ≤ g ⁻¹ᵁ U) (z : Γ(M, U))
    (s : Γ(N, U)) (T : X.Modules) (φ : (Scheme.Modules.pullback g).obj N ⟶ T) (t : Γ(T, V))
    (hφ : φ.app V (g.pullbackSectionsLE N U V hV s) = t) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫
        (Scheme.Modules.pullback g).obj M ◁ φ).app V
        (g.pullbackSectionsLE (M ⊗ N) U V hV (tmulRight M (L := N) (U := U) s z)) =
      tmulRight ((Scheme.Modules.pullback g).obj M) (L := T) (U := V) t
        (g.pullbackSectionsLE M U V hV z) := by
  have hδ : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app V
        (g.pullbackSectionsLE (M ⊗ N) U V hV (tmulRight M (L := N) (U := U) s z)) =
      tmulRight ((Scheme.Modules.pullback g).obj M) (L := (Scheme.Modules.pullback g).obj N)
        (U := V) (g.pullbackSectionsLE N U V hV s) (g.pullbackSectionsLE M U V hV z) := by
    simp only [tmulRight_apply]
    exact pullbackSectionsLE_delta_tmul g M N U V hV z s
  refine (congrArg (((Scheme.Modules.pullback g).obj M ◁ φ).app V) hδ).trans ?_
  refine (whiskerLeft_app_tmulRight ((Scheme.Modules.pullback g).obj M) _ _ _).trans ?_
  exact congrArg (fun t => tmulRight ((Scheme.Modules.pullback g).obj M) (L := T)
    (U := V) t (g.pullbackSectionsLE M U V hV z)) hφ

/-- The pullback of the unit section in tensor degree zero is the unit. -/
@[blueprint "HodgeAtoms.tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_one"]
theorem tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_one {X Y : Scheme.{0}} (g : X ⟶ Y)
    (M : Y.Modules) (L : X.Modules) (f : (Scheme.Modules.pullback g).obj M ⟶ L) (U : Y.Opens)
    (V : X.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    (TauCeti.tensorPowMap f 0).app V (((Scheme.Modules.pullback g).mapTensorPowIso M 0).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow M 0) U V hV (1 : Γ(Y, U)))) =
      (1 : Γ(X, V)) := by
  rw [TauCeti.tensorPowMap_zero]
  change ((Scheme.Modules.pullback g).mapTensorPowIso M 0).hom.app V _ = _
  rw [Functor.mapTensorPowIso_zero]
  exact pullback_η_app_pullbackSectionsLE_one g _ _ hV

/-- Pulling back a product of sections of tensor powers gives the product of the pullbacks. -/
@[blueprint "HodgeAtoms.tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_add"]
theorem tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_add {X Y : Scheme.{0}} (g : X ⟶ Y)
    (M : Y.Modules) (L : X.Modules) (f : (Scheme.Modules.pullback g).obj M ⟶ L) (U : Y.Opens)
    (V : X.Opens) (hV : V ≤ g ⁻¹ᵁ U) (m n : ℕ) (x : Γ(TauCeti.tensorPow M m, U))
    (y : Γ(TauCeti.tensorPow M n, U)) :
    (TauCeti.tensorPowMap f (m + n)).app V
        (((Scheme.Modules.pullback g).mapTensorPowIso M (m + n)).hom.app V
          (g.pullbackSectionsLE (TauCeti.tensorPow M (m + n)) U V hV
            ((TauCeti.tensorPowAddIso M n m).hom.app U
              (tmulRight (TauCeti.tensorPow M n) (L := TauCeti.tensorPow M m) (U := U) x y)))) =
      (TauCeti.tensorPowAddIso L n m).hom.app V
        (tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (U := V)
          ((TauCeti.tensorPowMap f m).app V
            (((Scheme.Modules.pullback g).mapTensorPowIso M m).hom.app V
              (g.pullbackSectionsLE (TauCeti.tensorPow M m) U V hV x)))
          ((TauCeti.tensorPowMap f n).app V
            (((Scheme.Modules.pullback g).mapTensorPowIso M n).hom.app V
              (g.pullbackSectionsLE (TauCeti.tensorPow M n) U V hV y)))) := by
  let F := Scheme.Modules.pullback g
  let xV := g.pullbackSectionsLE (TauCeti.tensorPow M m) U V hV x
  let yV := g.pullbackSectionsLE (TauCeti.tensorPow M n) U V hV y
  have h1 : g.pullbackSectionsLE (TauCeti.tensorPow M (m + n)) U V hV
        ((TauCeti.tensorPowAddIso M n m).hom.app U
          (tmulRight (TauCeti.tensorPow M n) (L := TauCeti.tensorPow M m) (U := U) x y)) =
      (F.map (TauCeti.tensorPowAddIso M n m).hom).app V
        ((Functor.LaxMonoidal.μ F (TauCeti.tensorPow M n) (TauCeti.tensorPow M m)).app V
          (tmulRight (F.obj (TauCeti.tensorPow M n)) (L := F.obj (TauCeti.tensorPow M m))
            (U := V) xV yV)) := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality g _ _ _ hV
      (TauCeti.tensorPowAddIso M n m).hom _).symm.trans (congrArg _ ?_)
    have hδ : (Functor.OplaxMonoidal.δ F (TauCeti.tensorPow M n) (TauCeti.tensorPow M m)).app V
          (g.pullbackSectionsLE (TauCeti.tensorPow M n ⊗ TauCeti.tensorPow M m) U V hV
            (tmulRight (TauCeti.tensorPow M n) (L := TauCeti.tensorPow M m) (U := U) x y)) =
        tmulRight (F.obj (TauCeti.tensorPow M n)) (L := F.obj (TauCeti.tensorPow M m))
          (U := V) xV yV := by
      simp only [tmulRight_apply]
      exact pullbackSectionsLE_delta_tmul g (TauCeti.tensorPow M n) (TauCeti.tensorPow M m)
        U V hV y x
    have hz := congrArg (fun z => (Functor.LaxMonoidal.μ F (TauCeti.tensorPow M n)
      (TauCeti.tensorPow M m)).app V z) hδ
    refine Eq.trans ?_ hz
    exact (congr($(Functor.Monoidal.δ_μ F (TauCeti.tensorPow M n)
      (TauCeti.tensorPow M m)).app V _)).symm
  have h2 : (F.mapTensorPowIso M (m + n)).hom.app V
        ((F.map (TauCeti.tensorPowAddIso M n m).hom).app V
          ((Functor.LaxMonoidal.μ F (TauCeti.tensorPow M n) (TauCeti.tensorPow M m)).app V
            (tmulRight (F.obj (TauCeti.tensorPow M n)) (L := F.obj (TauCeti.tensorPow M m))
              (U := V) xV yV))) =
      (TauCeti.tensorPowAddIso (F.obj M) n m).hom.app V
        (tmulRight (TauCeti.tensorPow (F.obj M) n) (L := TauCeti.tensorPow (F.obj M) m) (U := V)
          ((F.mapTensorPowIso M m).hom.app V xV) ((F.mapTensorPowIso M n).hom.app V yV)) := by
    refine (congr($(HilbertGraph.mapTensorPowIso_comp_tensorPowAddIso_hom F M n m).app V
      (tmulRight (F.obj (TauCeti.tensorPow M n)) (L := F.obj (TauCeti.tensorPow M m))
        (U := V) xV yV))).trans ?_
    exact congrArg _ (tensorHom_app_tmulRight (F.mapTensorPowIso M n).hom
      (F.mapTensorPowIso M m).hom xV yV)
  refine (congrArg (fun z => (TauCeti.tensorPowMap f (m + n)).app V
    ((F.mapTensorPowIso M (m + n)).hom.app V z)) h1).trans ?_
  refine (congrArg _ h2).trans ?_
  refine (congr($(tensorPowMap_addIso_hom f n m).app V
    (tmulRight (TauCeti.tensorPow (F.obj M) n) (L := TauCeti.tensorPow (F.obj M) m) (U := V)
      ((F.mapTensorPowIso M m).hom.app V xV)
      ((F.mapTensorPowIso M n).hom.app V yV)))).trans ?_
  exact congrArg _ (tensorHom_app_tmulRight (TauCeti.tensorPowMap f n)
    (TauCeti.tensorPowMap f m) _ _)

/-- Pulling back a section viewed in the first tensor power gives its pullback viewed in the first
tensor power. -/
@[blueprint "HodgeAtoms.tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_tmulRight"]
theorem tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_tmulRight {X Y : Scheme.{0}}
    (g : X ⟶ Y) (M : Y.Modules) (L : X.Modules) (f : (Scheme.Modules.pullback g).obj M ⟶ L)
    (U : Y.Opens) (V : X.Opens) (hV : V ≤ g ⁻¹ᵁ U) (z : Γ(M, U)) :
    (TauCeti.tensorPowMap f 1).app V (((Scheme.Modules.pullback g).mapTensorPowIso M 1).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow M 1) U V hV
          (tmulRight M (L := TauCeti.tensorPow M 0) (U := U) (1 : Γ(Y, U)) z))) =
      tmulRight L (L := TauCeti.tensorPow L 0) (U := V) (1 : Γ(X, V))
        (f.app V (g.pullbackSectionsLE M U V hV z)) := by
  have h : ((Scheme.Modules.pullback g).mapTensorPowIso M 1).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow M 1) U V hV
          (tmulRight M (L := TauCeti.tensorPow M 0) (U := U) (1 : Γ(Y, U)) z)) =
      tmulRight ((Scheme.Modules.pullback g).obj M)
        (L := TauCeti.tensorPow ((Scheme.Modules.pullback g).obj M) 0) (U := V) (1 : Γ(X, V))
        (g.pullbackSectionsLE M U V hV z) := by
    have h0 : (((Scheme.Modules.pullback g).mapTensorPowIso M 0).hom).app V
        (g.pullbackSectionsLE (TauCeti.tensorPow M 0) U V hV (1 : Γ(Y, U))) = (1 : Γ(X, V)) := by
      rw [Functor.mapTensorPowIso_zero]
      exact pullback_η_app_pullbackSectionsLE_one g _ _ hV
    rw [Functor.mapTensorPowIso_succ_hom]
    exact delta_whiskerLeft_app_pullbackSectionsLE_tmulRight g M (TauCeti.tensorPow M 0) U V hV z
      (1 : Γ(Y, U)) (TauCeti.tensorPow ((Scheme.Modules.pullback g).obj M) 0)
      (((Scheme.Modules.pullback g).mapTensorPowIso M 0).hom) (1 : Γ(X, V)) h0
  refine (congrArg ((TauCeti.tensorPowMap f 1).app V) h).trans ?_
  rw [TauCeti.tensorPowMap_succ]
  refine (tensorHom_app_tmulRight f (TauCeti.tensorPowMap f 0) (1 : Γ(X, V))
    (g.pullbackSectionsLE M U V hV z)).trans ?_
  rw [TauCeti.tensorPowMap_zero]
  rfl

end HodgeAtoms
