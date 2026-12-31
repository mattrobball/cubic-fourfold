module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

universe u

namespace HodgeAtoms

/-- The morphism of presheaves underlying a strong transformation between the discrete
pseudofunctors attached to two algebraic spaces. This is a transparent wrapper around
`homOfStrongTrans` with explicit endpoint presheaves. -/
abbrev homOfStrongTransAlg {A B : AlgSpace.{u}}
    (m : (ofAlgSpace A).toSchPseudofunctor.StrongTrans
      (ofAlgSpace B).toSchPseudofunctor) :
    A.obj ⟶ B.obj :=
  homOfStrongTrans (X := A.obj) (Y := B.obj) m

/-- For a morphism of algebraic spaces, the underlying presheaf map of its induced strong
transformation is the morphism itself. -/
lemma homOfStrongTransAlg_ofPresheafHom {A B : AlgSpace.{u}} (φ : A.obj ⟶ B.obj) :
    homOfStrongTransAlg (ofPresheafHom φ) = φ := by
  ext c x
  rfl

/-- Passing from strong transformations between the discrete pseudofunctors of algebraic spaces
to their underlying presheaf maps preserves composition. -/
lemma homOfStrongTransAlg_vcomp {A B C : AlgSpace.{u}}
    (f : (ofAlgSpace A).toSchPseudofunctor.StrongTrans
      (ofAlgSpace B).toSchPseudofunctor)
    (g : (ofAlgSpace B).toSchPseudofunctor.StrongTrans
      (ofAlgSpace C).toSchPseudofunctor) :
    homOfStrongTransAlg (f.vcomp g) =
      homOfStrongTransAlg f ≫ homOfStrongTransAlg g := by
  exact homOfStrongTrans_functorial.2.1 f g

/-- For a scheme chart `Q` of the étale site of an algebraic space `X`, an isomorphism
`e : X ≅ Z` and the map `g : X ⟶ Z` induced by `e`, the chart map to `Z` is compatible with the
underlying presheaf map of the chart structure map `Q.object.v`, through `e⁻¹`. -/
lemma schemeChartToBase_iso_chart_inv (X : AlgSpace.{u}) (Z : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj Z)
    (Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor)
    (g : (ofAlgSpace X).toSchPseudofunctor.StrongTrans
      (schemeStack Z).toSchPseudofunctor)
    (hg : g = ofPresheafHom e.hom.hom) :
    Q.chart.inv.hom ≫ homOfStrongTransAlg (A := Q.object.V) (B := X) Q.object.v =
      (AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom ≫ e.inv.hom := by
  have hcomp :
      homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj)
          (Y := (AlgSpace.ofScheme.obj Z).obj) (Q.toX.vcomp g) =
        (Q.chart.inv.hom ≫ homOfStrongTransAlg (A := Q.object.V) (B := X) Q.object.v) ≫
          e.hom.hom := by
    dsimp only [SchemeChartEtaleObjectData.toX]
    calc
      homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj)
          (Y := (AlgSpace.ofScheme.obj Z).obj)
          (((ofPresheafHom Q.chart.inv.hom).vcomp Q.object.v).vcomp g)
          = homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj) (Y := X.obj)
              ((ofPresheafHom Q.chart.inv.hom).vcomp Q.object.v) ≫
              homOfStrongTrans (X := X.obj) (Y := (AlgSpace.ofScheme.obj Z).obj) g :=
            homOfStrongTrans_functorial.2.1
              (f := (ofPresheafHom Q.chart.inv.hom).vcomp Q.object.v) (g := g)
      _ = (homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj) (Y := Q.object.V.obj)
              (ofPresheafHom Q.chart.inv.hom) ≫
              homOfStrongTrans (X := Q.object.V.obj) (Y := X.obj) Q.object.v) ≫
            homOfStrongTrans (X := X.obj) (Y := (AlgSpace.ofScheme.obj Z).obj) g :=
          congrArg
            (fun t => t ≫ homOfStrongTrans (X := X.obj)
              (Y := (AlgSpace.ofScheme.obj Z).obj) g)
            (homOfStrongTrans_functorial.2.1
              (f := ofPresheafHom Q.chart.inv.hom) (g := Q.object.v))
      _ = (Q.chart.inv.hom ≫ homOfStrongTransAlg (A := Q.object.V) (B := X) Q.object.v) ≫
            e.hom.hom := by
            have h1 : homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj)
                (Y := Q.object.V.obj) (ofPresheafHom Q.chart.inv.hom) = Q.chart.inv.hom := by
              ext c x
              rfl
            have h2 : homOfStrongTrans (X := X.obj)
                (Y := (AlgSpace.ofScheme.obj Z).obj) g = e.hom.hom := by
              rw [hg]
              ext c x
              rfl
            rw [h1, h2]
  have hyon : (AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom =
      homOfStrongTrans (X := (AlgSpace.ofScheme.obj Q.U).obj)
        (Y := (AlgSpace.ofScheme.obj Z).obj) (Q.toX.vcomp g) := by
    rw [AlgSpace.ofScheme_map_hom]
    dsimp only [schemeChartToBase]
    rw [yoneda.map_preimage]
    rfl
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 X.obj := by
    exact congrArg (fun m : X ⟶ X => m.hom) e.hom_inv_id
  rw [hyon, hcomp, Category.assoc, he, Category.comp_id]

/-- Restricting global sections of the pullback of a module along a morphism of over-schemes
preserves being an isomorphism under `bigSectionsEquiv`, provided the original sections are
identified through `bigSectionsEquiv` with an isomorphism. -/
lemma bigSectionsEquiv_isIso_of_isIso {Z : Scheme.{u}} (N : Z.Modules)
    {T T' : Over Z} (f : T ⟶ T')
    {s : Γ((Scheme.Modules.pullback T'.hom).obj N, ⊤)}
    (hs : IsIso (Scheme.Modules.bigSectionsEquiv N T' s)) :
    IsIso (Scheme.Modules.bigSectionsEquiv N T (Scheme.Modules.bigSectionsRestrict N f s)) := by
  rw [Scheme.Modules.bigSectionsEquiv_bigSectionsRestrict N f s]
  rw [TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom]
  infer_instance

end HodgeAtoms
