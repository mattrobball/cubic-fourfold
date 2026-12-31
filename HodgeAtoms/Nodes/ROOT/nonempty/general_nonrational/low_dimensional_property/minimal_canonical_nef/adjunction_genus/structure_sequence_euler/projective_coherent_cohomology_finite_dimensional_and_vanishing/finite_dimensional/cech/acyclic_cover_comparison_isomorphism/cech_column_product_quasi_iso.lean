module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_resolution_augmentation
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Algebra.Category.Grp.AB
import TauCeti.Algebra.Homology.ShortComplex.Limit

public section

open CategoryTheory TopologicalSpace Limits

namespace HodgeAtoms

/-- If the augmentation of an injective resolution, extended by zero to integer degrees,
induces a quasi-isomorphism on sections over each finite intersection, its product in each
Čech degree is a quasi-isomorphism in the resolution direction. -/
@[blueprint "cech_column_product_quasi_iso"]
theorem cechColumn_quasiIso_of_local
    (X : TopCat.{0}) (I : Type) (U : I → TopologicalSpace.Opens X)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (R : CategoryTheory.InjectiveResolution F) (p : ℤ)
    (h_local : ∀ (n : ℕ), (n : ℤ) = p → ∀ (a : Fin (n + 1) → I),
      let E := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        (CategoryTheory.evaluation (TopologicalSpace.Opens X)ᵒᵖ AddCommGrpCat.{0}).obj
          (Opposite.op (∏ᶜ fun j => U (a j)))
      letI : E.PreservesZeroMorphisms := inferInstance
      QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat))) :
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms I U
    QuasiIso (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).map
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat))).f p) := by
  dsimp only
  let C_U :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
  let : C_U.PreservesZeroMorphisms := cechResolutionAugmentation_preservesZeroMorphisms I U
  let φ := HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat
  let colMap := ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).map ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)).f p
  by_cases hp : ∃ n : ℕ, (n : ℤ) = p
  · obtain ⟨n, rfl⟩ := hp
    let E (a : Fin (n + 1) → I) :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        (CategoryTheory.evaluation (TopologicalSpace.Opens X)ᵒᵖ AddCommGrpCat.{0}).obj
          (Opposite.op (∏ᶜ fun j => U (a j)))
    have hpi : QuasiIso (Limits.Pi.map fun a : Fin (n + 1) → I =>
        ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
      TauCeti.quasiIso_pi_map _ (fun a => h_local n rfl a)
    let πCech (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
        (a : Fin (n + 1) → I) :
        ((CategoryTheory.cechComplexFunctor U).obj G.obj).X n ⟶ (E a).obj G :=
      Pi.π (fun a : Fin (n + 1) → I => (E a).obj G) a
    have hπCech_nat : ∀ {G₁ G₂ : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
        (ψ : G₁ ⟶ G₂) (a : Fin (n + 1) → I),
        ((CategoryTheory.cechComplexFunctor U).map ψ.hom).f n ≫ πCech G₂ a =
          πCech G₁ a ≫ (E a).map ψ := fun ψ a =>
      Pi.map_π (fun a : Fin (n + 1) → I => (E a).map ψ) a
    let proj (K : CochainComplex
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℤ)
        (a : Fin (n + 1) → I) :
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).X (n : ℤ) ⟶
          ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
      { f := fun q =>
          (HomologicalComplex.extendXIso
            ((CategoryTheory.cechComplexFunctor U).obj (K.X q).obj)
            ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom ≫
          πCech (K.X q) a
        comm' := fun q q' _ => by
          dsimp [C_U, HomologicalComplex₂.flipFunctor]
          rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          exact congrArg (_ ≫ ·) (hπCech_nat (K.d q q') a).symm }
    let cone (K : CochainComplex
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℤ) :
        Cone (Discrete.functor fun a : Fin (n + 1) → I =>
          ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
      Fan.mk _ (proj K)
    let isLim (K : CochainComplex
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℤ) :
        IsLimit (cone K) := by
      refine HomologicalComplex.isLimitOfEval _ _ (fun q => ?_)
      let eDiag : (Discrete.functor fun a : Fin (n + 1) → I =>
          ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⋙
            HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℤ) q ≅
          Discrete.functor (fun a : Fin (n + 1) → I => (E a).obj (K.X q)) :=
        Discrete.natIso fun _ => Iso.refl _
      let eX := HomologicalComplex.extendXIso
        ((CategoryTheory.cechComplexFunctor U).obj (K.X q).obj)
        ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl
      refine IsLimit.ofIsoLimit
        ((IsLimit.postcomposeInvEquiv eDiag
          (limit.cone (Discrete.functor fun a : Fin (n + 1) → I => (E a).obj (K.X q)))).symm
          (limit.isLimit _))
        { hom :=
          { hom := eX.inv
            w := fun ⟨a⟩ => by
              dsimp [cone, proj, eDiag, eX, πCech]
              erw [Iso.inv_hom_id_assoc, Category.comp_id] }
          inv :=
          { hom := eX.hom
            w := fun ⟨a⟩ => by
              dsimp [cone, proj, eDiag, eX, πCech]
              simp only [Discrete.natIso_inv_app, Iso.refl_inv, Category.comp_id]
              rfl }
          hom_inv_id := ConeMorphism.ext _ _ eX.inv_hom_id
          inv_hom_id := ConeMorphism.ext _ _ eX.hom_inv_id }
    let isoObj (K : CochainComplex
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℤ) :
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).X (n : ℤ) ≅
          ∏ᶜ (fun a : Fin (n + 1) → I => ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
      (isLim K).conePointUniqueUpToIso (limit.isLimit _)
    let S := ((CochainComplex.single₀ _).obj F).extend ComplexShape.embeddingUpNat
    let T := R.cocomplex.extend ComplexShape.embeddingUpNat
    have hsq : colMap ≫ (isoObj T).hom =
        (isoObj S).hom ≫ Limits.Pi.map (fun a : Fin (n + 1) → I =>
          ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
      apply limit.hom_ext
      rintro ⟨a⟩
      simp only [Category.assoc]
      dsimp only [isoObj]
      erw [IsLimit.conePointUniqueUpToIso_hom_comp,
        Pi.map_π (fun a : Fin (n + 1) → I =>
          ((E a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) a,
        IsLimit.conePointUniqueUpToIso_hom_comp_assoc]
      apply HomologicalComplex.hom_ext
      intro q
      dsimp [colMap, cone, proj, C_U, HomologicalComplex₂.flipFunctor, S, T]
      rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) (hπCech_nat (φ.f q) a)
    have hcomp : QuasiIso (colMap ≫ (isoObj T).hom) := by
      rw [hsq]
      infer_instance
    exact quasiIso_of_comp_right colMap (isoObj T).hom
  · have : ∀ q, IsIso (colMap.f q) := fun q => by
      have hsrc : IsZero ((((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((CochainComplex.single₀ _).obj F).extend ComplexShape.embeddingUpNat))).X p).X q) :=
        HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat p (fun m hm => hp ⟨m, hm⟩)
      have htgt : IsZero ((((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (R.cocomplex.extend ComplexShape.embeddingUpNat))).X p).X q) :=
        HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat p (fun m hm => hp ⟨m, hm⟩)
      exact isIso_of_source_target_iso_zero (colMap.f q) hsrc.isoZero htgt.isoZero
    have hiso : IsIso colMap := HomologicalComplex.Hom.isIso_of_components colMap
    infer_instance

end HodgeAtoms
