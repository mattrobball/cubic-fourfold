module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Constructors

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace HodgeAtoms.HilbertGraph

/-- A scheme over `S` that represents a `𝔾_m`-torsor and has a section over the open `V`
restricts over `V` to the multiplicative group of `V`. -/
theorem nonempty_iso_gm_of_gm_torsor {S : Scheme.{0}}
    (τ : Sheaf.Torsor ((abelianSheafToGrpSheaf _).obj (Scheme.Gm S)))
    {F : (Over S)ᵒᵖ ⥤ Type} (i : τ.sheaf.obj ≅ F) (R : Over S) (hR : F.RepresentableBy R)
    (V : S.Opens) (σ : Over.mk V.ι ⟶ R) :
    Nonempty (Over.mk (pullback.snd R.hom V.ι) ≅ (TauCeti.GroupScheme.Gm V.toScheme).X) := by
  let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm S)
  let unitEq : ∀ T : Over S, Γ(T.left, ⊤)ˣ ≃* G.obj.obj (op T) := fun T =>
    abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)
  have unit_map : ∀ {T T' : Over S} (f : T ⟶ T') (u : Γ(T'.left, ⊤)ˣ),
      G.obj.map f.op (unitEq T' u) = unitEq T (Units.map f.left.appTop.hom.toMonoidHom u) := by
    intro T T' f u
    refine (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) f.op
      (Multiplicative.ofAdd (Additive.ofMul
        (α := Γ(T'.left, ⊤)ˣ) u))).trans ?_
    exact congrArg (fun z => abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T) z)
      (Scheme.Gm_map_apply S f (Additive.ofMul u))
  let X : Over V.toScheme := Over.mk (pullback.snd R.hom V.ι)
  let M : Over V.toScheme ⥤ Over S := Over.map V.ι
  let adj := Over.mapPullbackAdj V.ι
  let base : (T : Over V.toScheme) → (M.obj T ⟶ Over.mk V.ι) := fun T =>
    Over.homMk T.hom rfl
  let a0 : τ.sheaf.obj.obj (op (Over.mk V.ι)) := i.inv.app (op (Over.mk V.ι)) (hR.homEquiv σ)
  let pt : (T : Over V.toScheme) → τ.sheaf.obj.obj (op (M.obj T)) := fun T =>
    τ.sheaf.obj.map (base T).op a0
  have act_bij : ∀ T : Over V.toScheme, Function.Bijective fun g : G.obj.obj (op (M.obj T)) =>
      (letI := τ.mulAction (op (M.obj T)); g • pt T) := by
    intro T
    letI := τ.mulAction (op (M.obj T))
    constructor
    · intro g g' h
      have := (τ.bijective (op (M.obj T))).1 (a₁ := (g, pt T)) (a₂ := (g', pt T))
        (Prod.ext h rfl)
      exact congrArg Prod.fst this
    · intro q
      obtain ⟨⟨g, p⟩, h⟩ := (τ.bijective (op (M.obj T))).2 (q, pt T)
      have h1 : g • p = q := congrArg Prod.fst h
      have h2 : p = pt T := congrArg Prod.snd h
      exact ⟨g, h2 ▸ h1⟩
  let act : (T : Over V.toScheme) → G.obj.obj (op (M.obj T)) ≃ τ.sheaf.obj.obj (op (M.obj T)) :=
    fun T => Equiv.ofBijective _ (act_bij T)
  let e : (T : Over V.toScheme) → (T ⟶ X) ≃ Γ(T.left, ⊤)ˣ := fun T =>
    (adj.homEquiv T R).symm.trans <| hR.homEquiv.trans <|
      (i.app (op (M.obj T))).toEquiv.symm.trans <| (act T).symm.trans
        (unitEq (M.obj T)).symm.toEquiv
  have e_spec : ∀ (T : Over V.toScheme) (f : T ⟶ X),
      (letI := τ.mulAction (op (M.obj T)); unitEq (M.obj T) (e T f) • pt T) =
        i.inv.app (op (M.obj T)) (hR.homEquiv ((adj.homEquiv T R).symm f)) := by
    intro T f
    letI := τ.mulAction (op (M.obj T))
    change unitEq (M.obj T) ((unitEq (M.obj T)).symm ((act T).symm _)) • pt T = _
    rw [MulEquiv.apply_symm_apply]
    exact (act T).apply_symm_apply _
  have e_nat : ∀ {Z Z' : Over V.toScheme} (h : Z ⟶ Z') (f : Z' ⟶ X),
      e Z (h ≫ f) = Units.map h.left.appTop.hom.toMonoidHom (e Z' f) := by
    intro Z Z' h f
    letI := τ.mulAction (op (M.obj Z))
    letI := τ.mulAction (op (M.obj Z'))
    apply (unitEq (M.obj Z)).injective
    apply (act_bij Z).1
    change unitEq (M.obj Z) (e Z (h ≫ f)) • pt Z =
      unitEq (M.obj Z) (Units.map h.left.appTop.hom.toMonoidHom (e Z' f)) • pt Z
    have hbase : M.map h ≫ base Z' = base Z :=
      Over.OverMorphism.ext (Over.w h)
    have hpt : τ.sheaf.obj.map (M.map h).op (pt Z') = pt Z := by
      change τ.sheaf.obj.map (M.map h).op (τ.sheaf.obj.map (base Z').op a0) =
        τ.sheaf.obj.map (base Z).op a0
      rw [← hbase, op_comp, Functor.map_comp]
      rfl
    have hu : G.obj.map (M.map h).op (unitEq (M.obj Z') (e Z' f)) =
        unitEq (M.obj Z) (Units.map h.left.appTop.hom.toMonoidHom (e Z' f)) :=
      unit_map (M.map h) (e Z' f)
    rw [e_spec Z (h ≫ f), ← hu, ← hpt, ← τ.map_smul, e_spec Z' f]
    have h1 : (adj.homEquiv Z R).symm (h ≫ f) = M.map h ≫ (adj.homEquiv Z' R).symm f :=
      adj.homEquiv_naturality_left_symm h f
    rw [h1, hR.homEquiv_comp]
    exact ConcreteCategory.congr_hom (i.inv.naturality (M.map h).op) _
  let E : (T : Over V.toScheme) → (T ⟶ X) ≃ (T ⟶ (TauCeti.GroupScheme.Gm V.toScheme).X) :=
    fun T => (e T).trans (TauCeti.GroupScheme.Gm.pointsMulEquiv T).symm.toEquiv
  have E_nat : ∀ {Z Z' : Over V.toScheme} (h : Z ⟶ Z') (f : Z' ⟶ X),
      E Z (h ≫ f) = h ≫ E Z' f := by
    intro Z Z' h f
    apply (TauCeti.GroupScheme.Gm.pointsMulEquiv Z).injective
    rw [TauCeti.GroupScheme.Gm.pointsMulEquiv_naturality]
    change TauCeti.GroupScheme.Gm.pointsMulEquiv Z
        ((TauCeti.GroupScheme.Gm.pointsMulEquiv Z).symm (e Z (h ≫ f))) =
      Units.map h.left.appTop.hom.toMonoidHom (TauCeti.GroupScheme.Gm.pointsMulEquiv Z'
        ((TauCeti.GroupScheme.Gm.pointsMulEquiv Z').symm (e Z' f)))
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact e_nat h f
  exact ⟨Yoneda.ext X (TauCeti.GroupScheme.Gm V.toScheme).X (fun f => E _ f)
    (fun g => (E _).symm g) (fun f => (E _).symm_apply_apply f)
    (fun g => (E _).apply_symm_apply g) (fun h f => E_nat h f)⟩

-- the instances for locality at the target need the pre-4.29 transparency to be found
set_option backward.isDefEq.respectTransparency.types false in
/-- A scheme over `S` that represents a `𝔾_m`-torsor with local sections is locally of finite
type and quasi-compact over `S`. -/
theorem locallyOfFiniteType_and_quasiCompact_of_gm_torsor {S : Scheme.{0}}
    (τ : Sheaf.Torsor ((abelianSheafToGrpSheaf _).obj (Scheme.Gm S)))
    {F : (Over S)ᵒᵖ ⥤ Type} (i : τ.sheaf.obj ≅ F) (R : Over S) (hR : F.RepresentableBy R)
    (hloc : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ Nonempty (Over.mk V.ι ⟶ R)) :
    LocallyOfFiniteType R.hom ∧ QuasiCompact R.hom := by
  choose V hxV hσ using hloc
  have hV : TopologicalSpace.IsOpenCover V :=
    TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  have hloc' : ∀ x : S, LocallyOfFiniteType (pullback.snd R.hom (V x).ι) ∧
      QuasiCompact (pullback.snd R.hom (V x).ι) := by
    intro x
    obtain ⟨σ⟩ := hσ x
    obtain ⟨iso⟩ := nonempty_iso_gm_of_gm_torsor τ i R hR (V x) σ
    have hw : iso.hom.left ≫ (TauCeti.GroupScheme.Gm (V x).toScheme).X.hom =
        pullback.snd R.hom (V x).ι := Over.w iso.hom
    have hiso : IsIso iso.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map iso.hom))
    have h1 : LocallyOfFiniteType (TauCeti.GroupScheme.Gm (V x).toScheme).X.hom := by
      change LocallyOfFiniteType (pullback.snd
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{0} ℤ)).X.hom _)
      infer_instance
    have h2 : QuasiCompact (TauCeti.GroupScheme.Gm (V x).toScheme).X.hom := by
      have : IsAffine (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme
          (ULift.{0} ℤ)).X.left :=
        TauCeti.DiagonalizableGroup.isAffine_groupScheme (ULift.{0} ℤ) _
      change QuasiCompact (pullback.snd
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{0} ℤ)).X.hom _)
      infer_instance
    rw [← hw]
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFiniteType)
      (S.openCoverOfIsOpenCover V hV) (fun x => (hloc' x).1),
    IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact)
      (S.openCoverOfIsOpenCover V hV) (fun x => (hloc' x).2)⟩

end HodgeAtoms.HilbertGraph
