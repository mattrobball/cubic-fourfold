module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.trans_data
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.component
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.nat_x
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.nat_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Descent of morphisms into a stack along a smooth atlas (Stacks 04X3/046Q): a morphism
out of the atlas scheme `A.U` into an algebraic stack `𝒴` over `S`, lying over the structure
map, whose values on two atlas points with isomorphic images in `𝒳` are identified by `θ`,
naturally in the base scheme and satisfying the cocycle condition, descends to a morphism
`𝒳 ⟶ 𝒴` over `S` whose composite with the atlas `A.map` is 2-isomorphic to the given morphism,
compatibly with `θ`. This is the public form of private D1 in
`to_algebraic_stack_map_ess_surj.lean`, with the hypothesis `IsAlgebraicStack 𝒴.X` added.

Search record (revbridge2): `bp search "descent of morphisms into a stack" --also "stack axiom
effective descent data" --also "glue morphisms along a cover with compatible isomorphisms"
--also "IsStack" --also "Pseudofunctor.IsStack descent" --also "effective epi descent data
equivalence"` and `bp search --name IsStack` gave Mathlib `CategoryTheory.Pseudofunctor.IsStack`
/ `IsStackFor.essSurj_of_sieve`, project `HodgeAtoms.Stack.sliceExtension_effectiveDescent`
(object descent in a slice extension) and `HodgeAtoms.Stack.stackEtaleDescent_toAlgSpace`
(discrete algebraic-space target only). In the Stacks library (not in the `bp search` index),
`AlgebraicSpaceStackKernelPairDescent.exists_hom_of_kernelPair` and
`AlgebraicSpaceStackOneMorphismDescent.exists_hom_of_isEtaleCovering` descend 1-morphisms out
of an algebraic space over a fixed big site `B` along an étale covering only; D1 needs a morphism
out of a stack `𝒳` over all schemes along a smooth atlas, so no provider specializes directly.

Proof sketch: for `x` in `𝒳(T)`, cover `T` by schemes admitting a lift to `A.U` (atlas smooth
surjective); `ψ` gives objects of `𝒴` locally and `θ` is their descent datum along that cover,
effective since `𝒴.X` is an algebraic stack, hence a stack for the fppf topology; naturality and
cocycle for `θ` give functoriality in `x` and the stated `η`-compatibility, and the morphism
sheaves of `𝒴` glue the 2-isomorphisms. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent"]
theorem exists_hom_of_atlasDescent_toStack {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    ∃ p : StackOver.Hom 𝒳 𝒴,
      ∃ η : Pseudofunctor.StrongTrans.Modification
          (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
            𝒴.X.toSchPseudofunctor)) ψ,
        (∀ (T : Scheme.{u})
          (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
          IsIso ((η.app (.mk (op T))).toNatTrans.app a)) ∧
        ∀ {T : Scheme.{u}}
          {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
          (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
            (A.map.app (.mk (op T))).toFunctor.obj b),
          ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
            (η.app (.mk (op T))).toNatTrans.app b =
          (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom := by
  obtain ⟨pobj, cov, ce, cs, cε, cα, hdata⟩ :=
    exists_atlasDescentObjData A ψ hψstr θ hθnat hθcoc
  obtain ⟨pmap, hpmap⟩ :=
    exists_atlasDescentMap A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata
  obtain ⟨pLeft, hpLeftObj, hpmapEq, hpLeftNat⟩ :=
    exists_atlasDescentTrans A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
  obtain ⟨αfam, -, hαfam⟩ :=
    exists_atlasDescentAtlasIso A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata
  obtain ⟨η, hηiso, hηθ⟩ :=
    exists_atlasDescentModification A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
      pLeft hpLeftObj hpmapEq hpLeftNat αfam hαfam
  refine ⟨StackOver.Hom.mk' pLeft ?_, η, hηiso, ?_⟩
  · intro T x
    show 𝒴.str ((pLeft.app (.mk (op T))).toFunctor.obj x) = 𝒳.str x
    rw [hpLeftObj x]
    exact (hdata x).2.2.1
  · intro T a b e
    exact hηθ e

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of descent of morphisms into a stack along a smooth atlas (Stacks 04X3/046Q):
1-morphisms `p q : 𝒳 ⟶ 𝒴` over `S` into an algebraic stack `𝒴` that agree on the atlas `A`
with the same `ψ`, through invertible modifications compatible with the same descent
identification `θ`, are 2-isomorphic over `S` by a modification restricting on the atlas to the
composite of the given modifications. This is the public all-schemes form of the uniqueness
step used by private D3 in `to_algebraic_stack_map_ess_surj.lean`.

Proof sketch: the component of the required 2-isomorphism at an object of `𝒳` over `T` is, over
a cover of `T` lifting to the atlas, the composite of the two atlas components; `θ`-compatibility
shows this is independent of the lift, and the morphism sheaves (Isom sheaves) of the stack
`𝒴.X` glue these local isomorphisms uniquely to a global modification, invertible since its
atlas restrictions are. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique"]
theorem modification_unique_of_atlasAgreement {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (p q : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηp : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (ηq : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (q.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (hηp : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηp.app (.mk (op T))).toNatTrans.app a))
    (hηq : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηq.app (.mk (op T))).toNatTrans.app a))
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hηpθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηp.app (.mk (op T))).toNatTrans.app b =
      (ηp.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (hηqθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((q.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηq.app (.mk (op T))).toNatTrans.app b =
      (ηq.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom) :
    ∃ η : Pseudofunctor.StrongTrans.Modification
        (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
        (q.left : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor),
      (∀ (T : Scheme.{u})
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        IsIso ((η.app (.mk (op T))).toNatTrans.app x)) ∧
      ∀ (T : Scheme.{u})
        (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
        (η.app (.mk (op T))).toNatTrans.app
            ((A.map.app (.mk (op T))).toFunctor.obj a) ≫
          (ηq.app (.mk (op T))).toNatTrans.app a =
        (ηp.app (.mk (op T))).toNatTrans.app a := by
  obtain ⟨Φ, hΦiso, hΦchar⟩ := exists_atlasCandidateComponent A h𝒴 p q ψ ηp ηq hηp hηq θ
    hηpθ hηqθ
  refine ⟨{
    app := fun X => {
      toNatTrans := {
        app := fun x => Φ x
        naturality := fun {a b} φ =>
          atlasCandidateComponent_nat_x A p q ψ ηp ηq hηp hηq θ hηpθ hηqθ Φ hΦchar φ }
    }
    naturality := ?_
  }, fun T x => hΦiso x, fun T att => ?_⟩
  · intro a b f
    obtain ⟨⟨T⟩⟩ := a
    obtain ⟨⟨T'⟩⟩ := b
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    exact atlasCandidateComponent_nat_base A p q ψ ηp ηq hηp hηq Φ hΦchar f.as.unop x
  · -- The component at an atlas point, characterised at the identity lift.
    set x₀ := (A.map.app (.mk (op T))).toFunctor.obj att with hx₀def
    set ε₀ := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).app x₀).symm
      with hε₀def
    have h1 : Φ x₀ =
        ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app
          ((p.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
          (𝒴.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map (Φ x₀) ≫
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).app
            ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom := by
      have hnat : ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app
            ((p.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
          (𝒴.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map (Φ x₀) =
        Φ x₀ ≫ ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app
          ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom :=
        ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.naturality
          (Φ x₀)).symm
      calc Φ x₀ = Φ x₀ ≫ ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId
              (.mk (op T)))).symm.app ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).app
              ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom := by
            simp
        _ = ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app
              ((p.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
            (𝒴.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map (Φ x₀) ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).app
              ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom := by
            rw [← Category.assoc, ← hnat]
            simp [Category.assoc]
    have h2 := hΦchar x₀ (𝟙 T) ε₀
    calc Φ x₀ ≫ (ηq.app (.mk (op T))).toNatTrans.app att
        = ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app
            ((p.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (𝟙 T) ε₀).hom ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).app
              ((q.left.app (.mk (op T))).toFunctor.obj x₀)).hom ≫
            (ηq.app (.mk (op T))).toNatTrans.app att := by
          nth_rewrite 1 [h1]
          rw [h2]
          simp [Category.assoc]
      _ = (ηp.app (.mk (op T))).toNatTrans.app att := by
          have hbetaQhom : (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).hom =
              (q.left.naturality (𝟙 T).op.toLoc).inv.toNatTrans.app x₀ ≫
                (q.left.app (.mk (op T))).toFunctor.map
                  (((𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).hom.toNatTrans.app x₀) ≫
                (ηq.app (.mk (op T))).toNatTrans.app att := by
            rw [atlasBetaIso_hom]
            simp [hε₀def]
          have hnatid : (q.left.naturality (𝟙 T).op.toLoc).inv.toNatTrans.app x₀ =
              (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app
                  ((q.left.app (.mk (op T))).toFunctor.obj x₀) ≫
                (q.left.app (.mk (op T))).toFunctor.map
                  (((𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.toNatTrans.app x₀) :=
            CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_inv_app q.left
              (.mk (op T)) x₀
          rw [hnatid] at hbetaQhom
          have hbetaQhom2 : (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).hom =
              (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app
                  ((q.left.app (.mk (op T))).toFunctor.obj x₀) ≫
                (ηq.app (.mk (op T))).toNatTrans.app att := by
            rw [hbetaQhom]
            simp [Category.assoc, ← Functor.map_comp_assoc]
          have hbetaQcancel : (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).inv ≫
                (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app
                  ((q.left.app (.mk (op T))).toFunctor.obj x₀) ≫
                (ηq.app (.mk (op T))).toNatTrans.app att = 𝟙 _ := by
            calc (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).inv ≫
                  (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app
                    ((q.left.app (.mk (op T))).toFunctor.obj x₀) ≫
                  (ηq.app (.mk (op T))).toNatTrans.app att
                = (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).inv ≫
                  (atlasBetaIso A ψ q.left ηq hηq (𝟙 T) ε₀).hom := by
                  rw [hbetaQhom2]
              _ = 𝟙 _ := Iso.inv_hom_id _
          simp [atlasCandidateIso_hom, atlasBetaIso_hom, hε₀def,
            CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_inv_app,
            ← Functor.map_comp_assoc, Category.assoc]
          have hbetaQcancel2 : (atlasBetaIso A ψ q.left ηq hηq (𝟙 T)
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).app x₀).symm).inv ≫
                (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app
                  ((q.left.app (.mk (op T))).toFunctor.obj x₀) ≫
                (ηq.app (.mk (op T))).toNatTrans.app att = 𝟙 _ := hbetaQcancel
          rw [hbetaQcancel2]
          simp

end HodgeAtoms.Stack.StacksBridge
