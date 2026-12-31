module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_ring_hom
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_bijective
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The function field of the coarse space identifies with the compatible functions on
the generic residual gerbe. The identification is specified by evaluation on the gerbe. -/
@[blueprint "stack_coarse_generic_function_field"]
theorem coarseGenericFunctionField {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    ∃! a : substackFunctionField X W ≃+* functionField X.X ξ,
      let c := selectedCoarseDenseAffineOpen X W
      let V := c.2.2.1
      letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
      let i := (ClosedSubstack.inclusionOver X W.W).left
      ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        ∀ f : substackFunctionField X W,
          (a f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  classical
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  have hFac := coarseGenericFactorization_exists X W ξ hξ
  have hRing := coarseGenericRingHom X W ξ hξ
  have hBij := coarseGenericBijective X W ξ hξ
  have hFac' := hFac
  have hRing' := hRing
  have hBij' := hBij
  obtain ⟨φ, hφ⟩ := hRing'
  have hBijφ : Function.Bijective φ := hBij' φ hφ
  let a : substackFunctionField X W ≃+* functionField X.X ξ := RingEquiv.ofBijective φ hBijφ
  have haProp : ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        ∀ f : substackFunctionField X W,
          (a f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
    intro T x hT hx g hg f
    have h := hφ f T x hT hx g hg
    have ha : (a f : ↥(functionField X.X ξ)) = φ f := rfl
    rw [ha]
    exact h
  refine ⟨a, haProp, ?_⟩
  intro b hb
  -- b is any ring iso satisfying the same property, show b = a
  have hRing_b : b.toRingHom = φ := by
    apply RingHom.ext
    intro f
    -- show (b f).1 = (φ f).1 as functions on the product, i.e. for all X-pairs a, they agree
    apply Subtype.ext
    funext ap
    -- ap is an X-pair over ξ, lift it to W via hFac'
    obtain ⟨⟨T, y⟩, hT, hy⟩ := ap
    obtain ⟨x, g, hIso, hg⟩ := hFac' T y hT hy
    have haW : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} := ⟨⟨T, y⟩, hT, hy⟩
    have hbW : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
      ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, by
        intro t
        have hIso' : (i.app (.mk (op T))).toFunctor.obj x ≅ y := Classical.choice hIso
        have hEq : StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t =
            StackPoints.ofObj y t := coarseGenericPoint_eq_of_iso _ _ hIso' t
        show StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ
        rw [hEq, hy t]⟩
    -- the value at haW equals value at hbW via the id morphism and the iso, because both b f and φ f are in the subring
    have hIso' : (i.app (.mk (op T))).toFunctor.obj x ≅ y := Classical.choice hIso
    have hIsoSymm : y ≅ (i.app (.mk (op T))).toFunctor.obj x := hIso'.symm
    have hW : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ := by
        intro t
        have hEq : StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t =
            StackPoints.ofObj y t := coarseGenericPoint_eq_of_iso _ _ hIso' t
        show StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ
        rw [hEq, hy t]
    have hId_b : (b.toRingHom f).1 ⟨⟨T, y⟩, hT, hy⟩ = (b.toRingHom f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := by
      have hmem := (b.toRingHom f).property
      have hIsoPull : y ≅ (X.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj ((i.app (.mk (op T))).toFunctor.obj x) :=
        hIsoSymm.trans ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app _)
      have h := hmem ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ ⟨⟨T, y⟩, hT, hy⟩ (𝟙 T) ⟨hIsoPull⟩
      simpa [Scheme.Hom.appTop] using h
    have hId_φ : (φ f).1 ⟨⟨T, y⟩, hT, hy⟩ = (φ f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ := by
      have hmem := (φ f).property
      have hIsoPull : y ≅ (X.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj ((i.app (.mk (op T))).toFunctor.obj x) :=
        hIsoSymm.trans ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app _)
      have h := hmem ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ ⟨⟨T, y⟩, hT, hy⟩ (𝟙 T) ⟨hIsoPull⟩
      simpa [Scheme.Hom.appTop] using h
    -- at hbW both b and φ equal g* f by hb and haProp (or hφ)
    have hbEq : (b.toRingHom f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hW⟩ =
        g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) :=
      hb T x hT hW g hg f
    have hφEq := hφ f T x hT (by
        intro t
        have hIso'' : (i.app (.mk (op T))).toFunctor.obj x ≅ y := Classical.choice hIso
        have hEq : StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t =
            StackPoints.ofObj y t := coarseGenericPoint_eq_of_iso _ _ hIso'' t
        rw [hEq, hy t]) g hg
    rw [hId_b, hbEq, hId_φ, hφEq]
  apply RingEquiv.ext
  intro f
  have h1 : b f = φ f := by
    have h := RingHom.ext_iff.mp hRing_b f
    exact h
  have h2 : a f = φ f := rfl
  rw [h1, h2]

end HodgeAtoms.Stack
