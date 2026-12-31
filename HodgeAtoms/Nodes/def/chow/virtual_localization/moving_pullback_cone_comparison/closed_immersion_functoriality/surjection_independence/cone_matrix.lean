module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.pullback_free_coords
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_conormal_degree_one_mono
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Free

/-!
# Two maps of a normal cone to a bundle, one of them given by a surjection, differ by a matrix
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A map from a free sheaf to a quasicoherent sheaf on an affine scheme lifts along every surjection of
quasicoherent sheaves. -/
theorem exists_lift_free_of_isAffine {U : Scheme.{u}} [IsAffine U] (I : Type u) [Finite I] {P Q : U.Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (f : P ⟶ Q) [Epi f]
    (q : (FiniteLocallyFreeSheaf.free U I).obj ⟶ Q) :
    ∃ a : (FiniteLocallyFreeSheaf.free U I).obj ⟶ P, a ≫ f = q := by
  have hs := f.app_surjective_of_epi_of_isAffineOpen (⊤ : U.Opens) (isAffineOpen_top U)
  have h : ∀ i : I, ∃ s : 𝟙_ U.Modules ⟶ P, s ≫ f = SheafOfModules.ιFree i ≫ q := by
    intro i
    let v : 𝟙_ U.Modules ⟶ Q := SheafOfModules.ιFree i ≫ q
    obtain ⟨t, ht⟩ := hs (Q.unitHomEquivTop v)
    refine ⟨P.unitHomEquivTop.symm t, Q.unitHomEquivTop.injective ?_⟩
    refine (Scheme.Modules.unitHomEquivTop_comp P (P.unitHomEquivTop.symm t) f).trans ?_
    rw [Equiv.apply_symm_apply]
    exact ht
  choose s hs' using h
  refine ⟨Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I) s,
    FiniteLocallyFreeSheaf.free_obj_hom_ext fun i => ?_⟩
  refine Eq.trans ?_ (hs' i)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
    (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) s i))

/-- A map from a sheaf isomorphic to a free sheaf to a quasicoherent sheaf on an affine scheme lifts along
every surjection of quasicoherent sheaves. -/
theorem exists_lift_of_iso_free {U : Scheme.{u}} [IsAffine U] (I : Type u) [Finite I] {M P Q : U.Modules}
    (d : (FiniteLocallyFreeSheaf.free U I).obj ≅ M) [P.IsQuasicoherent] [Q.IsQuasicoherent] (f : P ⟶ Q)
    [Epi f] (q : M ⟶ Q) : ∃ a : M ⟶ P, a ≫ f = q := by
  obtain ⟨a, ha⟩ := exists_lift_free_of_isAffine I f (d.hom ≫ q)
  exact ⟨d.inv ≫ a, by rw [Category.assoc, ha, Iso.inv_hom_id_assoc]⟩

/-- Every map of free sheaves of finite rank is given by a matrix. -/
theorem exists_freeMatrixHom_eq {U : Scheme.{u}} {I J : Type u} [Fintype I] [Fintype J]
    (φ : FiniteLocallyFreeSheaf.free U I ⟶ FiniteLocallyFreeSheaf.free U J) :
    ∃ A : Matrix J I Γ(U, ⊤), FiniteLocallyFreeSheaf.freeMatrixHom A = φ := by
  let A : Matrix J I Γ(U, ⊤) := fun j i =>
    FiniteLocallyFreeSheaf.unitHomFreeEquiv U J (SheafOfModules.ιFree i ≫ φ.hom) j
  refine ⟨A, FiniteLocallyFreeSheaf.free_hom_ext fun i => ?_⟩
  exact (FiniteLocallyFreeSheaf.ιFree_freeMatrixHom A i).trans
    ((FiniteLocallyFreeSheaf.unitHomFreeEquiv U J).symm_apply_apply (SheafOfModules.ιFree i ≫ φ.hom))

/-- A matrix acts on the coordinates of points of the total space of a free bundle. -/
theorem totalSpaceFreeHomEquiv_freeMatrixHom {U : Scheme.{u}} {I J : Type u} [Fintype I] [Fintype J]
    (A : Matrix J I Γ(U, ⊤)) (T : Over U)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((totalSpaceScheme U).obj (FiniteLocallyFreeSheaf.free U I))) :
    totalSpaceFreeHomEquiv J T (t ≫ (MorphismProperty.Over.forget _ _ U).map
        ((totalSpaceScheme U).map (FiniteLocallyFreeSheaf.freeMatrixHom A))) =
      (A.map (Scheme.Hom.appTop T.hom)).mulVec (totalSpaceFreeHomEquiv I T t) := by
  classical
  have h : ∀ {L : Type u} [Fintype L] (t : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((totalSpaceScheme U).obj (FiniteLocallyFreeSheaf.free U L))),
      totalSpaceFreeHomEquiv L T t = FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left L
        (totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free U L) T t ≫
          (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom L).hom) := by
    intro L _ t
    rw [← totalSpaceHomEquiv_trans_pullbackFreeSectionsEquiv, Equiv.trans_apply,
      pullbackFreeSectionsEquiv_eq_unitHomFreeEquiv]
  rw [h, h]
  exact unitHomFreeEquiv_totalSpaceHomEquiv_comp_map A T t

/-- The dual of a trivialized bundle is isomorphic to the free sheaf. -/
theorem nonempty_free_iso_dual {U : Scheme.{u}} (E : FiniteLocallyFreeSheaf U) {I : Type u} [Finite I]
    (e : E ≅ FiniteLocallyFreeSheaf.free U I) :
    Nonempty ((FiniteLocallyFreeSheaf.free U I).obj ≅ E.dual.obj) := by
  have d₁ : (FiniteLocallyFreeSheaf.free U I).obj ≅ (FiniteLocallyFreeSheaf.free U I).dual.obj :=
    (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso (FiniteLocallyFreeSheaf.freeIsoDual U I)
  have d₂ : (FiniteLocallyFreeSheaf.free U I).dual.obj ≅ E.dual.obj :=
    (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op)
  exact ⟨d₁ ≪≫ d₂⟩

/-- **Two maps of a normal cone to a bundle differ by a matrix.** Let `i : U ⟶ T` be a closed immersion with
`U` affine, `E` a bundle on `U` with a trivialization `e`, and `q₀`, `q₁` maps from the dual of `E` to the
conormal sheaf, `q₀` surjective. The coordinates of the map of the normal cone to `E` given by `q₁` are a
matrix of functions on `U` times those of the map given by `q₀`. -/
theorem exists_matrix_normalConeToTotalSpace {U T : Scheme.{u}} [IsAffine U] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U) {I : Type u} [Fintype I]
    (e : E ≅ FiniteLocallyFreeSheaf.free U I) (q₀ q₁ : E.dual.obj ⟶ i.conormal.obj) [Epi q₀] :
    ∃ A : Matrix I I Γ(U, ⊤),
      totalSpaceFreeHomEquiv I (Over.mk i.normalConeToBase) (normalConeToTotalSpace i E q₁ ≫
          (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom)) =
        (A.map (Scheme.Hom.appTop i.normalConeToBase)).mulVec
          (totalSpaceFreeHomEquiv I (Over.mk i.normalConeToBase) (normalConeToTotalSpace i E q₀ ≫
            (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom))) := by
  have : (FiniteLocallyFreeSheaf.dualFunctor (X := U)).IsEquivalence :=
    FiniteLocallyFreeSheaf.dualEquiv_inverse (X := U) ▸
      (FiniteLocallyFreeSheaf.dualEquiv (X := U)).isEquivalence_inverse
  -- the dual of `E` is free
  obtain ⟨d⟩ := nonempty_free_iso_dual E e
  have : (i.conormal.obj).IsQuasicoherent := i.conormal.property
  obtain ⟨a, ha⟩ := exists_lift_of_iso_free I
    d q₀ q₁
  let a' : FiniteLocallyFreeSheaf.dualFunctor.obj (op E) ⟶ FiniteLocallyFreeSheaf.dualFunctor.obj (op E) :=
    ObjectProperty.homMk a
  let φ : E ⟶ E := (FiniteLocallyFreeSheaf.dualFunctor.preimage a').unop
  have hφ : FiniteLocallyFreeSheaf.dualFunctor.map φ.op = a' :=
    FiniteLocallyFreeSheaf.dualFunctor.map_preimage a'
  obtain ⟨A, hA⟩ := exists_freeMatrixHom_eq (e.inv ≫ φ ≫ e.hom)
  refine ⟨A, ?_⟩
  let FU := MorphismProperty.Over.forget (@IsAffineHom) ⊤ U
  have h₁ : normalConeToTotalSpace i E q₁ =
      normalConeToTotalSpace i E q₀ ≫ FU.map ((totalSpaceScheme U).map φ) := by
    rw [normalConeToTotalSpace_comp_totalSpaceScheme_map, hφ]
    exact congrArg (normalConeToTotalSpace i E) ha.symm
  have h₂ : FU.map ((totalSpaceScheme U).map φ) ≫ FU.map ((totalSpaceScheme U).map e.hom) =
      FU.map ((totalSpaceScheme U).map e.hom) ≫
        FU.map ((totalSpaceScheme U).map (FiniteLocallyFreeSheaf.freeMatrixHom A)) := by
    rw [← FU.map_comp, ← FU.map_comp, ← Functor.map_comp, ← Functor.map_comp, hA,
      Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ (totalSpaceFreeHomEquiv_freeMatrixHom A (Over.mk i.normalConeToBase) _)
  refine congrArg _ ?_
  rw [h₁, Category.assoc, Category.assoc]
  exact congrArg (normalConeToTotalSpace i E q₀ ≫ ·) h₂

end HodgeAtoms.Stack
