module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp
import StacksFrontier.CategoryTheory.Sites.Hypercovering.SpectralSequenceSecondPage

public section
open CategoryTheory Limits DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {A B C D : Type v} [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} B]
  [HasDerivedCategory.{u} C] [HasDerivedCategory.{u} D]
  (F : A ⥤ B) (K : B ⥤ D) (G : A ⥤ C) (L : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "H[" A "," n "]" => DerivedCategory.homologyFunctor A n
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "T[" F "," n "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F n
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The two homology comparisons of a composite on a complex are the comparison
of the composite under the canonical factorizations through localization. -/
theorem markedDerivedHomologyPair (n : ℤ) (X : CochainComplex A ℤ) :
    (T[K,n]).hom.app ((D[F]).obj (Q.obj X)) ≫ K.map ((T[F,n]).hom.app (Q.obj X)) =
    (H[D,n]).map ((D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X)) ≫
      (homologyFunctorFactors D n).hom.app ((C[K]).obj ((C[F]).obj X)) ≫
        ((X.sc n).mapHomologyIso (F ⋙ K)).hom ≫
          (F ⋙ K).map ((homologyFunctorFactors A n).inv.app X) := by
  have h := (T[K,n]).hom.naturality ((QF[F]).hom.app X)
  simp only [Functor.comp_map] at h
  rw [Functor.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj,
    K.map_comp, ← reassoc_of% h]
  rw [Functor.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj,
    Stacks.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  congr 1
  congr 1
  congr 1
  congr 1
  exact ((homologyFunctorFactors B n).app ((C[F]).obj X)).inv_hom_id_map_assoc K _

variable (σ : F ⋙ K ⟶ G ⋙ L) (J : D[F] ⋙ D[K] ⟶ D[G] ⋙ D[L])
  (hJ : ∀ X : CochainComplex A ℤ,
    J.app (Q.obj X) ≫ (D[L]).map ((QF[G]).hom.app X) ≫ (QF[L]).hom.app ((C[G]).obj X) =
    ((D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X)) ≫
      Q.map ((mapCochainSquare σ).app X))

include hJ in
/-- A square of exact functors compatible with complexes acts on derived
homology of a localized complex by the original transformation. -/
theorem markedDerivedHomologyApp (n : ℤ) (X : CochainComplex A ℤ) :
    (H[D,n]).map (J.app (Q.obj X)) ≫ (T[L,n]).hom.app ((D[G]).obj (Q.obj X)) ≫
      L.map ((T[G,n]).hom.app (Q.obj X)) =
    (T[K,n]).hom.app ((D[F]).obj (Q.obj X)) ≫ K.map ((T[F,n]).hom.app (Q.obj X)) ≫
      σ.app ((H[A,n]).obj (Q.obj X)) := by
  have hn := (homologyFunctorFactors D n).hom.naturality ((mapCochainSquare σ).app X)
  simp only [Functor.comp_map] at hn
  have hs := Stacks.CategoryTheory.ShortComplex.mapHomologyIso_hom_natTrans
    (X.sc n) (F ⋙ K) (G ⋙ L) σ
  rw [markedDerivedHomologyPair G L, ← Category.assoc ((T[K,n]).hom.app _),
    markedDerivedHomologyPair F K, ← Functor.map_comp_assoc, hJ, Functor.map_comp,
    Category.assoc, reassoc_of% hn]
  simp only [Category.assoc]
  congr 1
  congr 1
  exact ((reassoc_of% hs) ((G ⋙ L).map ((homologyFunctorFactors A n).inv.app X))).trans (congrArg (((X.sc n).mapHomologyIso (F ⋙ K)).hom ≫ ·)
    (σ.naturality ((homologyFunctorFactors A n).inv.app X)).symm)

include hJ in
/-- The comparison for an exact square compatible with complexes induces
the given square on homology in every degree. -/
theorem markedDerivedHomologySquare (n : ℤ) (T : DerivedCategory A) :
    (H[D,n]).map (J.app T) ≫ (T[L,n]).hom.app ((D[G]).obj T) ≫ L.map ((T[G,n]).hom.app T) =
    (T[K,n]).hom.app ((D[F]).obj T) ≫ K.map ((T[F,n]).hom.app T) ≫ σ.app ((H[A,n]).obj T) := by
  let lhs : (D[F] ⋙ D[K]) ⋙ H[D,n] ⟶ H[A,n] ⋙ G ⋙ L :=
    Functor.whiskerRight J (H[D,n]) ≫ Functor.whiskerLeft (D[G]) (T[L,n]).hom ≫
      Functor.whiskerRight (T[G,n]).hom L
  let rhs : (D[F] ⋙ D[K]) ⋙ H[D,n] ⟶ H[A,n] ⋙ G ⋙ L :=
    Functor.whiskerLeft (D[F]) (T[K,n]).hom ≫ Functor.whiskerRight (T[F,n]).hom K ≫
      Functor.whiskerLeft (H[A,n]) σ
  have he : lhs = rhs := Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ))
    (fun X => markedDerivedHomologyApp F K G L σ J hJ n X)
  exact NatTrans.congr_app he T

end HodgeAtoms.Stack
