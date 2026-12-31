module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false

theorem bigJFixed_model_pulled {Q : StackOver base}
    {W : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(W)}
    (x : StackOver.Hom Q M(W,k,β)) (T : PrestableTheory W k β) (μ : T.CurveModel) :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ {D : StackOver base} (q : StackOver.Hom Q D) (a : StackOver.Hom D T.base)
    (b : Cell(Q.X,T.B; x.left.vcomp T.p,q.left.vcomp a.left)),
    let V := twoFibreProductStack q.left (pulledCurves a.left T.q)
    let L := pulledFamilyMap T.p T.q q.left x.left a.left b
    let C := twoFibreProductStack a.left T.q
    let πC : StackInGroupoids.Hom C D.X := pulledCurves a.left T.q
    ∀ (j : Fin k) (s : StackInGroupoids.Hom D.X C)
      (c : Cell(D.X,D.X; Pseudofunctor.StrongTrans.id D.X.toSchPseudofunctor, s.vcomp πC)),
    (∀ (S : Scheme.{0}) (d : D.X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point a.left S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[a.left,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[a.left,⟨op S⟩].obj d)).marking j) →
    let r : StackInGroupoids.Hom Q.X V := pulledCurveSection q.left s c
(∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[r.vcomp L,⟨op S⟩].obj w) =
      (μ.family (fib[T.p,⟨op S⟩].obj (fib[π,⟨op S⟩].obj
        (fib[r.vcomp L,⟨op S⟩].obj w)))).marking j) := by
  intro M₀ U π D q a b V L C πC j s c hm r S w
  have transfer {X Y Z : Family k S} {f : X ⟶ Z} {g : Y ⟶ Z}
      {u : Spaces.AlgSpace.ofScheme.obj S ⟶ (familyOf X).space.left}
      {v : Spaces.AlgSpace.ofScheme.obj S ⟶ (familyOf Y).space.left}
      (e : u.hom ≫ (familyHom f).left.hom = v.hom ≫ (familyHom g).left.hom)
      (h : v = (familyOf Y).marking j) : u = (familyOf X).marking j := by
    apply (bigJFixed_mark_plain f u j).mp
    have h' := (bigJFixed_mark_plain g v j).mpr h
    apply InducedCategory.hom_ext
    exact e.trans (congrArg InducedCategory.Hom.hom h')
  have h := μ.toCurveStackModel.point_pulledFamilyMap_hom T.p q.left x.left a.left b S
    (fib[r,⟨op S⟩].obj w)
  exact transfer h ((bigJFixed_mark_plain _ _ j).mp (hm S (fib[q.left,⟨op S⟩].obj w)))

end HodgeAtoms.Stack
