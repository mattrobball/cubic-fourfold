module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.FieldTheory.Galois.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_of_substack
import Mathlib.FieldTheory.Normal.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.neighborhood_of_etale_fiber.residue_separable
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_chart_factor_of_generic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_chart_etaleAt_of_generic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_chart_residue_of_generic
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalStructure.OpenCopies

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- At the generic atlas point, let `x` be isomorphic to the pullback of the atlas
object `w` along `Spec κ(u) → U`. On an open neighbourhood `j : U' → U` of `u`,
the coarse image of `j* w` factors through the selected dense affine open `V`
by an étale map `φ`. Its residue map agrees with the map induced by the coarse
generic factorization `g` of `x`, via the residue isomorphisms for `j` and `β`.
The geometric step is étaleness over the generic gerbe (Stacks Project,
Tags 06QK, 0DUT, 06QI, 06QJ, 0CJ1), followed by restriction to the étale locus. -/
private theorem exists_etaleCoarseChartMap_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (x : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (U.residueField u)))))
      (_ : Nonempty (x ≅
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w))
      (hx : ∀ s : Spec (U.residueField u),
        StackPoints.ofObj ((i.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) s = ξ)
      (g : Spec (U.residueField u) ⟶ Spec K),
      c.2.2.2.1.app (op (Spec (U.residueField u)))
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) →
      ∃ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V)
        (β : ↥K ≃+* ↥(V.residueField (φ u'))),
        ∃ (hju : j u' = u) (hφu' : φ u' = genericPoint V),
          IsOpenImmersion j ∧ Etale φ ∧
          c.2.2.2.1.app (op U') φ = pt c.1.left.obj
            ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) ∧
          ∀ a : ↥(V.residueField (φ u')),
            (φ.residueFieldMap u').hom a =
              (j.residueFieldMap u').hom
                ((U.residueFieldCongr hju).inv
                  ((Scheme.ΓSpecIso (U.residueField u)).hom
                    (g.appTop ((Scheme.ΓSpecIso K).inv (β.symm a))))) := by
  classical
  dsimp only
  intro x hxiso hx g hg
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨U₀, j₀, u₀, φ₀, hju₀, hφ₀, hj₀, hchart₀⟩ :=
    coarseGenericChartFactor_of_generic X W ξ U t hEtale hSurj hclosure u hu
      x hxiso hx g hg
  haveI : IsOpenImmersion j₀ := hj₀
  have hEtAt : Stacks.AlgebraicGeometry.EtaleAt φ₀ u₀ :=
    coarseGenericChartEtaleAt_of_generic X W ξ U t hEtale hSurj hclosure u hu
      U₀ j₀ u₀ φ₀ hju₀ hφ₀ hj₀ hchart₀
  obtain ⟨Ω, huΩ, hEtΩ⟩ := Stacks.AlgebraicGeometry.exists_open_etale_of_etaleAt φ₀ hEtAt
  have hju' : (Ω.ι ≫ j₀) ⟨u₀, huΩ⟩ = u := hju₀
  have hφ' : (Ω.ι ≫ φ₀) ⟨u₀, huΩ⟩ = genericPoint V := hφ₀
  have hchart : c.2.2.2.1.app (op Ω.toScheme) (Ω.ι ≫ φ₀) =
      pt c.1.left.obj
        ((c.2.1.left.app (.mk (op Ω.toScheme))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map (Ω.ι ≫ j₀).op.toLoc).toFunctor.obj w)) := by
    have hL : c.2.2.2.1.app (op Ω.toScheme) (Ω.ι ≫ φ₀) =
        c.1.left.obj.map Ω.ι.op (c.2.2.2.1.app (op U₀) φ₀) := by
      rw [← c.2.2.2.1.naturality_apply Ω.ι.op φ₀]
      simp
    have hR : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op Ω.toScheme))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map (Ω.ι ≫ j₀).op.toLoc).toFunctor.obj w)) =
        c.1.left.obj.map Ω.ι.op
          (pt c.1.left.obj
            ((c.2.1.left.app (.mk (op U₀))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map j₀.op.toLoc).toFunctor.obj w))) := by
      have hiso := (Cat.Hom.toNatIso
        (W.W.toStack.toSchPseudofunctor.mapComp j₀.op.toLoc Ω.ι.op.toLoc)).app w
      have hiso2 : ((W.W.toStack.toSchPseudofunctor.map (Ω.ι ≫ j₀).op.toLoc).toFunctor.obj w) ≅
          ((W.W.toStack.toSchPseudofunctor.map Ω.ι.op.toLoc).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map j₀.op.toLoc).toFunctor.obj w)) :=
        eqToIso (congrArg (fun f => (W.W.toStack.toSchPseudofunctor.map f).toFunctor.obj w)
          (show (Ω.ι ≫ j₀).op.toLoc = j₀.op.toLoc ≫ Ω.ι.op.toLoc from rfl)) ≪≫ hiso
      refine (hom_eq c.1.left.obj
        ((c.2.1.left.app (.mk (op Ω.toScheme))).toFunctor.mapIso hiso2).hom).trans ?_
      exact (hom_eq c.1.left.obj
        ((Cat.Hom.toNatIso (c.2.1.left.naturality Ω.ι.op.toLoc)).app
          ((W.W.toStack.toSchPseudofunctor.map j₀.op.toLoc).toFunctor.obj w)).hom)
    rw [hL, hR, hchart₀]
  obtain ⟨β, hres⟩ :=
    coarseGenericChartResidue_of_generic X W ξ U t hEtale hSurj hclosure u hu
      x hxiso hx g hg Ω.toScheme (Ω.ι ≫ j₀) ⟨u₀, huΩ⟩ (Ω.ι ≫ φ₀) hju' hφ' hchart
  exact ⟨Ω.toScheme, Ω.ι ≫ j₀, ⟨u₀, huΩ⟩, Ω.ι ≫ φ₀, β, hju', hφ',
    inferInstance, hEtΩ, hchart, hres⟩

/-- For an object isomorphic to the restriction of the atlas at `u`, express
the residue-field compatibility of its étale coarse chart using a common
element of the residue field at `j u'`. -/
private theorem exists_etale_coarseChart_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (x : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (U.residueField u)))))
      (_ : Nonempty (x ≅
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w))
      (hx : ∀ s : Spec (U.residueField u),
        StackPoints.ofObj ((i.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) s = ξ)
      (g : Spec (U.residueField u) ⟶ Spec K),
      c.2.2.2.1.app (op (Spec (U.residueField u)))
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) →
      ∃ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V)
        (β : ↥K ≃+* ↥(V.residueField (φ u'))),
        ∃ (hju : j u' = u) (hφu' : φ u' = genericPoint V),
          IsOpenImmersion j ∧ Etale φ ∧
          c.2.2.2.1.app (op U') φ = pt c.1.left.obj
            ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) ∧
          ∀ a : ↥(V.residueField (φ u')),
            ∃ b : ↥(U.residueField (j u')),
              (j.residueFieldMap u').hom b = (φ.residueFieldMap u').hom a ∧
              (U.residueFieldCongr hju).hom b =
                (Scheme.ΓSpecIso (U.residueField u)).hom
                  (g.appTop ((Scheme.ΓSpecIso K).inv (β.symm a))) := by
  classical
  dsimp only
  intro x hxt hx g hg
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  obtain ⟨U', j, u', φ, β, hju, hφu', hjOpen, hφEtale, hchart, hres⟩ :=
    exists_etaleCoarseChartMap_of_generic X W ξ U t hEtale hSurj hclosure u hu x hxt hx g hg
  refine ⟨U', j, u', φ, β, hju, hφu', hjOpen, hφEtale, hchart, ?_⟩
  intro a
  let b : ↥(U.residueField (j u')) :=
    (U.residueFieldCongr hju).inv
      ((Scheme.ΓSpecIso (U.residueField u)).hom
        (g.appTop ((Scheme.ΓSpecIso K).inv (β.symm a))))
  refine ⟨b, ?_, ?_⟩
  · exact (hres a).symm
  · exact CategoryTheory.Iso.inv_hom_id_apply (U.residueFieldCongr hju) _

/-- The coarse generic factorization `g` of the atlas restriction at `u` (or
any object isomorphic to it) makes `κ(u)` finite separable over `K`. Transport
the residue extension of the étale chart along the chart isomorphisms. -/
private theorem finiteSeparable_atlasResidueField_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (x : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (U.residueField u)))))
      (_ : Nonempty (x ≅
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w))
      (hx : ∀ s : Spec (U.residueField u),
        StackPoints.ofObj ((i.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) s = ξ)
      (g : Spec (U.residueField u) ⟶ Spec K),
      c.2.2.2.1.app (op (Spec (U.residueField u)))
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) →
      ∃ (_ : Algebra K ↥(U.residueField u)) (_ : Module.Finite K ↥(U.residueField u))
        (_ : Algebra.IsSeparable K ↥(U.residueField u)),
        ∀ f₀ : K,
          g.appTop ((Scheme.ΓSpecIso K).inv f₀) =
            (Scheme.ΓSpecIso (U.residueField u)).inv
              (algebraMap K ↥(U.residueField u) f₀) := by
  classical
  dsimp only
  intro x hxt hx g hg
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨U', j, u', φ, β, hju, hφu', hjOpen, hφEtale, _hchart, hcompat⟩ :=
    exists_etale_coarseChart_of_generic X W ξ U t hEtale hSurj hclosure u hu x hxt hx g hg
  haveI : IsOpenImmersion j := hjOpen
  haveI : Etale φ := hφEtale
  -- The residue extension at `u'` for the étale chart `φ`, over the residue
  -- field of `V` at `φ u'`: finite by local quasi-finiteness, separable by
  -- formal unramifiedness of the fibre (02GH at the scheme level).
  letI : Algebra ↥(V.residueField (φ u')) ↥(U'.residueField u') :=
    (φ.residueFieldMap u').hom.toAlgebra
  haveI : Module.Finite ↥(V.residueField (φ u')) ↥(U'.residueField u') :=
    Scheme.Hom.finite_residueField φ u'
  haveI hsepL : Algebra.IsSeparable ↥(V.residueField (φ u')) ↥(U'.residueField u') := by
    have hx := isSeparable_residueField_of_formallyUnramified_fiber φ u'
      (inferInstanceAs (FormallyUnramified
        (Limits.pullback.snd φ (V.fromSpecResidueField (φ u')))))
    haveI := hx
    exact Algebra.IsSeparable.of_equiv_equiv
      (RingEquiv.refl (V.residueField (φ u')) :
        ↥(V.residueField (φ u')) ≃+* IsLocalRing.ResidueField ↥(V.presheaf.stalk (φ u')))
      (RingEquiv.refl (U'.residueField u') :
        ↥(U'.residueField u') ≃+* IsLocalRing.ResidueField ↥(U'.presheaf.stalk u'))
      (by
        ext a
        obtain ⟨b, rfl⟩ := V.residue_surjective (φ u') a
        rfl)
  -- Transport the base along `β : K ≃ κ(V)(φ u')`.
  letI : Algebra ↥K ↥(U'.residueField u') :=
    ((φ.residueFieldMap u').hom.comp β.toRingHom).toAlgebra
  haveI : Module.Finite ↥K ↥(U'.residueField u') :=
    Module.Finite.of_surjective (σ := β.symm.toRingHom)
      { toFun := id
        map_add' := fun x y => rfl
        map_smul' := fun c m => by
          simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
      Function.surjective_id
  haveI : Algebra.IsSeparable ↥K ↥(U'.residueField u') :=
    Algebra.IsSeparable.of_equiv_equiv β.symm (RingEquiv.refl _) (by
      ext a
      simp [RingHom.algebraMap_toAlgebra])
  -- Transport the target along the open-immersion residue isomorphism.
  let e2 : ↥(U'.residueField u') ≃+* ↥(U.residueField u) :=
    (asIso (j.residueFieldMap u')).symm.commRingCatIsoToRingEquiv.trans
      (U.residueFieldCongr hju).commRingCatIsoToRingEquiv
  letI : Algebra ↥K ↥(U.residueField u) :=
    (e2.toRingHom.comp ((φ.residueFieldMap u').hom.comp β.toRingHom)).toAlgebra
  let eAlg : ↥(U'.residueField u') ≃ₐ[↥K] ↥(U.residueField u) :=
    { e2 with map_smul' := fun a m => map_mul e2 _ _ }
  haveI : Module.Finite ↥K ↥(U.residueField u) :=
    Module.Finite.equiv eAlg.toLinearEquiv
  haveI : Algebra.IsSeparable ↥K ↥(U.residueField u) :=
    Algebra.IsSeparable.of_equiv_equiv β.symm e2 (by
      ext a
      simp [RingHom.algebraMap_toAlgebra])
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro f₀
  have h1 : (algebraMap ↥K ↥(U.residueField u)) f₀ =
      (U.residueFieldCongr hju).hom
        ((asIso (j.residueFieldMap u')).inv ((φ.residueFieldMap u').hom (β f₀))) := rfl
  obtain ⟨b, hb1, hb2⟩ := hcompat (β f₀)
  simp only [RingEquiv.symm_apply_apply] at hb2
  have hinv : (asIso (j.residueFieldMap u')).inv
      ((φ.residueFieldMap u').hom (β f₀)) = b := by
    rw [← hb1]
    simp
  rw [h1, hinv, hb2]
  simp

/-- Restrict the atlas to the residue field of a point over `ξ`. Factoring its
coarse image through `Spec K` gives a field-valued point over a finite separable
extension of `K` by `finiteSeparable_atlasResidueField_of_generic`. -/
private theorem exists_finiteSeparableFieldPoint_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∃ (N₀ : Type u) (_ : Field N₀) (_ : Algebra K N₀)
        (_ : Module.Finite K N₀) (_ : Algebra.IsSeparable K N₀),
      ∃ (y₀ : W.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec (CommRingCat.of N₀))))),
      ∃ (hT₀ : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of N₀))),
      ∃ (hx₀ : ∀ t : Spec (CommRingCat.of N₀),
          StackPoints.ofObj
            ((i.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀) t = ξ),
      ∃ (g₀ : Spec (CommRingCat.of N₀) ⟶ Spec K),
        c.2.2.2.1.app (op (Spec (CommRingCat.of N₀)))
            (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj
            ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀) ∧
        ∀ f₀ : K,
          g₀.appTop ((Scheme.ΓSpecIso K).inv f₀) =
            (Scheme.ΓSpecIso (CommRingCat.of N₀)).inv (algebraMap K N₀ f₀) := by
  classical
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨U, t, hEtale, hSurjective, hclosure⟩ := hξ
  have hξmem : ξ ∈ Set.range (StackPoints.ofScheme (t.vcomp i)) := by
    rw [← hclosure]
    exact subset_closure rfl
  obtain ⟨u, hu⟩ := hξmem
  let T := Spec (U.residueField u)
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let z := (i.app (.mk (op U))).toFunctor.obj w
  let y := (X.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj z
  have hT : AlgebraicGeometry.IsReduced T := by infer_instance
  let s₀ : T := Classical.choice (inferInstance : Nonempty T)
  have hEq : StackPoints.ofObj y s₀ = StackPoints.ofObj z u := by
    apply Quot.sound
    let L := Spec (T.residueField s₀)
    let f := T.fromSpecResidueField s₀
    refine ⟨L, ⟨T.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, f, ?_⟩
    exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op L)))).app
      ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)⟩
  have hy : ∀ s : T, StackPoints.ofObj y s = ξ := by
    intro s
    have hs : s = s₀ := Subsingleton.elim _ _
    subst s
    exact hEq.trans hu
  -- Factor the coarse image of the atlas restriction itself.
  let x := (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w
  have hxy : (i.app (.mk (op T))).toFunctor.obj x ≅ y :=
    (Cat.Hom.toNatIso (i.naturality (U.fromSpecResidueField u).op.toLoc)).app w
  have hx : ∀ s : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) s = ξ :=
    fun s => (coarseGenericPoint_eq_of_iso _ _ hxy s).trans (hy s)
  obtain ⟨g, hg⟩ := coarseGenericFactorization_of_substack X W ξ
    ⟨U, t, hEtale, hSurjective, hclosure⟩ T x hT hx
  obtain ⟨hAlg, hFin, hSep, hformula⟩ :=
    finiteSeparable_atlasResidueField_of_generic X W ξ U t hEtale hSurjective hclosure
      u hu x ⟨Iso.refl x⟩ hx g hg
  letI : Algebra K ↥(U.residueField u) := hAlg
  letI : Module.Finite K ↥(U.residueField u) := hFin
  letI : Algebra.IsSeparable K ↥(U.residueField u) := hSep
  exact ⟨↥(U.residueField u), inferInstance, inferInstance, inferInstance,
    inferInstance, x, hT, hx, g, hg, hformula⟩

/-- The closure hypothesis makes `ξ` the generic point of `W`. Its image under the selected
coarse map is the generic point of `V`, so the generic residual fiber is over
`K = V.functionField`. It is a reduced locally Noetherian one-point Deligne--Mumford stack.
Stacks Project, Lemma 101.28.12 (Tag 06QK), makes it a gerbe over a reduced locally
Noetherian one-point algebraic space. Theorem 106.13.9 (Tag 0DUT) gives flat base change for
the selected coarse moduli map, so uniqueness of coarse moduli spaces identifies that gerbe
base with `Spec K`. Lemma 101.28.8 (Tag 06QI) makes the gerbe map flat and
locally of finite presentation, and Proposition 101.28.9 (Tag 06QJ) gives the same properties
for its relative inertia. Deligne--Mumfordness makes this inertia unramified, hence étale.
Lemma 101.36.10 (Tag 0CJ1) makes the gerbe étale over `K`. The base-changed atlas is nonempty
and étale over `K`, so Morphisms of Schemes, Lemma 29.37.7 (Tag 02GH) gives a point with
finite separable residue field over `K`; a finite Galois closure supplies the required
extension. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_test_neutral_galois"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTestNeutralGalois
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∃ (N : Type u) (_ : Field N) (_ : Algebra K N)
        (_ : Module.Finite K N) (_ : IsGalois K N),
      ∃ (y : W.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec (CommRingCat.of N))))),
      ∃ (hT : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of N))),
      ∃ (hx : ∀ t : Spec (CommRingCat.of N),
          StackPoints.ofObj
            ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y) t = ξ),
      ∃ (g : Spec (CommRingCat.of N) ⟶ Spec K),
        c.2.2.2.1.app (op (Spec (CommRingCat.of N)))
            (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj
            ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y) ∧
        ∀ f₀ : K,
          g.appTop ((Scheme.ΓSpecIso K).inv f₀) =
            (Scheme.ΓSpecIso (CommRingCat.of N)).inv (algebraMap K N f₀) := by
  classical
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨N₀, hN₀Field, hN₀Alg, hN₀Fin, hN₀Sep, y₀, hT₀, hx₀, g₀, hg₀, hg₀f⟩ :=
    exists_finiteSeparableFieldPoint_of_generic X W ξ hξ
  letI : Field N₀ := hN₀Field
  letI : Algebra K N₀ := hN₀Alg
  letI : Module.Finite K N₀ := hN₀Fin
  letI : Algebra.IsSeparable K N₀ := hN₀Sep
  letI : Field K := inferInstance
  -- Embed `N₀` in an algebraic closure and take its normal closure over `K`.
  let ι : N₀ →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  haveI : FiniteDimensional K ι.fieldRange := ι.toLinearMap.finiteDimensional_range
  haveI : Algebra.IsSeparable K ι.fieldRange :=
    AlgEquiv.Algebra.isSeparable ι.equivFieldRange
  let Nc := IntermediateField.normalClosure K ι.fieldRange (AlgebraicClosure K)
  haveI : FiniteDimensional K Nc := inferInstance
  haveI : IsGalois K Nc := inferInstance
  haveI : Module.Finite K Nc := inferInstance
  let φ : N₀ →ₐ[K] Nc :=
    { toFun := fun x => ⟨ι x, IntermediateField.le_normalClosure _ ⟨x, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp
      commutes' := by intro r; ext; simp [ι.commutes r] }
  let h : Spec (CommRingCat.of Nc) ⟶ Spec (CommRingCat.of N₀) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  let y : W.W.toStack.toSchPseudofunctor.obj (.mk (op (Spec (CommRingCat.of Nc)))) :=
    (W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj y₀
  -- Pullback invariance of the stack point of an object.
  have hPull : ∀ {S U : Scheme.{u}} (q : U ⟶ S)
      (z : X.X.toSchPseudofunctor.obj (.mk (op S))) (t : U),
      StackPoints.ofObj ((X.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z) t =
        StackPoints.ofObj z (q t) := by
    intro S U q z t
    show (Quot.mk _ _) = (Quot.mk _ _)
    refine Quot.sound ⟨Spec (U.residueField t),
      ⟨U.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (q.residueFieldMap t), ⟨?_⟩⟩
    have hComm : Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t) =
        U.fromSpecResidueField t ≫ q :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField q t
    have hMid : q.op.toLoc ≫ (U.fromSpecResidueField t).op.toLoc =
        (S.fromSpecResidueField (q t)).op.toLoc ≫ (Spec.map (q.residueFieldMap t)).op.toLoc := by
      change (U.fromSpecResidueField t ≫ q).op.toLoc =
        (Spec.map (q.residueFieldMap t) ≫ S.fromSpecResidueField (q t)).op.toLoc
      rw [hComm]
    exact (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField t)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp q.op.toLoc (U.fromSpecResidueField t).op.toLoc)).symm.app z ≪≫
      eqToIso (by rw [hMid]) ≪≫
      (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp
          (S.fromSpecResidueField (q t)).op.toLoc
          (Spec.map (q.residueFieldMap t)).op.toLoc)).app z
  have hiso : ((i.app (.mk (op (Spec (CommRingCat.of Nc))))).toFunctor.obj y) ≅
      (X.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        ((i.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀) :=
    (Cat.Hom.toNatIso (i.naturality h.op.toLoc)).app y₀
  have hx : ∀ t : Spec (CommRingCat.of Nc),
      StackPoints.ofObj
        ((i.app (.mk (op (Spec (CommRingCat.of Nc))))).toFunctor.obj y) t = ξ := by
    intro t
    exact (coarseGenericPoint_eq_of_iso _ _ hiso t).trans
      ((hPull h _ t).trans (hx₀ (h t)))
  -- Transport of the coarse generic-point equation along `h`.
  have hNat : pt c.1.left.obj
        ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of Nc))))).toFunctor.obj y) =
      c.1.left.obj.map h.op
        (pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀)) := by
    have hIso := (Cat.Hom.toNatIso (c.2.1.left.naturality h.op.toLoc)).app y₀
    exact hom_eq c.1.left.obj hIso.hom
  have hJ : c.1.left.obj.map h.op
        (ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of N₀))))
          (g₀ ≫ V.fromSpecStalk (genericPoint V))) =
      ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of Nc))))
        (h ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V))) := by
    have hh : ConcreteCategory.hom
          (c.2.2.2.1.app (op (Spec (CommRingCat.of N₀))) ≫ c.1.left.obj.map h.op)
          (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
        ConcreteCategory.hom
          ((yoneda.obj V).map h.op ≫ c.2.2.2.1.app (op (Spec (CommRingCat.of Nc))))
          (g₀ ≫ V.fromSpecStalk (genericPoint V)) := by
      rw [c.2.2.2.1.naturality h.op]
    simpa using hh
  have hg₀' : ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of N₀))))
        (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
      pt c.1.left.obj
        ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀) := hg₀
  have hcoarse : c.2.2.2.1.app (op (Spec (CommRingCat.of Nc)))
        ((h ≫ g₀) ≫ V.fromSpecStalk (genericPoint V)) =
      pt c.1.left.obj
        ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of Nc))))).toFunctor.obj y) := by
    calc ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of Nc))))
          ((h ≫ g₀) ≫ V.fromSpecStalk (genericPoint V))
        = ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of Nc))))
            (h ≫ (g₀ ≫ V.fromSpecStalk (genericPoint V))) := by
          rw [Category.assoc]
      _ = c.1.left.obj.map h.op
            (ConcreteCategory.hom (c.2.2.2.1.app (op (Spec (CommRingCat.of N₀))))
              (g₀ ≫ V.fromSpecStalk (genericPoint V))) := hJ.symm
      _ = c.1.left.obj.map h.op
            (pt c.1.left.obj
              ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N₀))))).toFunctor.obj y₀)) := by
          rw [hg₀']
      _ = pt c.1.left.obj
            ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of Nc))))).toFunctor.obj y) :=
        hNat.symm
  have hφapp : ∀ a : N₀,
      h.appTop ((Scheme.ΓSpecIso (CommRingCat.of N₀)).inv a) =
        (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv (φ a) := by
    intro a
    calc h.appTop ((Scheme.ΓSpecIso (CommRingCat.of N₀)).inv a)
        = (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv
            ((Scheme.ΓSpecIso (CommRingCat.of Nc)).hom
              (h.appTop ((Scheme.ΓSpecIso (CommRingCat.of N₀)).inv a))) := by simp
      _ = (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv (φ a) := by
          congr 1
          have hn := AlgebraicGeometry.Scheme.ΓSpecIso_naturality
            (CommRingCat.ofHom φ.toRingHom)
          have h2 := CategoryTheory.ConcreteCategory.congr_hom hn
            ((Scheme.ΓSpecIso (CommRingCat.of N₀)).inv a)
          simp only [CategoryTheory.hom_comp, Function.comp_apply,
            CategoryTheory.Iso.inv_hom_id_apply] at h2
          exact h2
  have hformula : ∀ f₀ : K,
      (h ≫ g₀).appTop ((Scheme.ΓSpecIso K).inv f₀) =
        (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv (algebraMap K Nc f₀) := by
    intro f₀
    calc (h ≫ g₀).appTop ((Scheme.ΓSpecIso K).inv f₀)
        = h.appTop (g₀.appTop ((Scheme.ΓSpecIso K).inv f₀)) := rfl
      _ = h.appTop ((Scheme.ΓSpecIso (CommRingCat.of N₀)).inv (algebraMap K N₀ f₀)) := by
          rw [hg₀f f₀]
      _ = (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv (φ (algebraMap K N₀ f₀)) :=
          hφapp _
      _ = (Scheme.ΓSpecIso (CommRingCat.of Nc)).inv (algebraMap K Nc f₀) := by
          rw [φ.commutes]
  exact ⟨Nc, inferInstance, inferInstance, inferInstance, inferInstance, y,
    inferInstance, hx, h ≫ g₀, hcoarse, hformula⟩

end HodgeAtoms.Stack
