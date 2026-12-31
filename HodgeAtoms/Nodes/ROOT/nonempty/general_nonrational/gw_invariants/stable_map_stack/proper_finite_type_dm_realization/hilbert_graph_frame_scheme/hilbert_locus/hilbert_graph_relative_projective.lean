module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph





/-- On each affine chart of the projective-bundle gluing, the chosen twist restricts to the
degree-one Serre twist of that chart. -/
theorem relativeProjectiveO1_chart (B : Scheme.{u}) (e : ℕ) :
    let F := relativeProjectiveCarrier B e
    haveI : F.IsQuasicoherent := (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).property
    ∀ U : B.affineOpens,
      letI : IsOpenImmersion (colimit.ι (projectiveBundleGluingData F).functor U) :=
        (projectiveBundleGluingData F).cover.map_prop U
      Nonempty ((Scheme.Modules.restrictFunctor
          (colimit.ι (projectiveBundleGluingData F).functor U)).obj
          (relativeProjectiveO1 B e).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) Γ(F, U)) 1) :=
  Classical.choose_spec (relativeProjectiveE_package B e).2.2

end HodgeAtoms.HilbertGraph
