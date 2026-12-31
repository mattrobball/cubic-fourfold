module

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_label_cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_gauge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_transition_system

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The linearization acts on the pullbacks at all marked tests of a family
of torsors. On arrows preserving the mark this is ordinary base change. -/
theorem contact_marked_transport {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
    (v : ∀ x, (torsorTotalSpace G).obj (R.obj x) ⟶ ({ X := X, mod := act } : Mod (Over S₀) G.X))
    (hv : ∀ {x y} (k : x ⟶ y), (torsorTotalSpace G).map (R.map k) ≫ v y = v x) :
    letI : ModObj G.X (Over.mk X.hom) := act
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    ∀ ev : ∀ x, Sec x → ((R.obj x).base ⟶ X),
    (∀ x s, ev x s = s.val ≫ (v x).hom) →
    let f := fun x (s : Sec x) => χ.inv.app x ≫ (ev x s).left
    let M := fun x (s : Sec x) => (Scheme.Modules.pullback (f x s)).obj L.obj
    ∃ c : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
        (Scheme.Modules.pullback k.base).obj (M y t) ≅ M x s,
      (∀ x s, (c (𝟙 x) s s).hom = (Scheme.Modules.pullbackId x.base).hom.app (M x s)) ∧
      (∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (l : y ⟶ z)
        (s : Sec x) (t : Sec y) (u : Sec z),
        (c (k ≫ l) s u).hom = (Scheme.Modules.pullbackComp k.base l.base).inv.app (M z u) ≫
          (Scheme.Modules.pullback k.base).map (c l t u).hom ≫ (c k s t).hom) ∧
      (∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
        s.val ≫ E.map (R.map k) = (R.map k).base ≫ t.val →
        ∃ h : k.base ≫ f y t = f x s,
          (c k s t).hom = (Scheme.Modules.pullbackComp k.base (f y t)).hom.app L.obj ≫
            (Scheme.Modules.pullbackCongr h).hom.app L.obj) ∧
        ∀ x (s t : Sec x) (g : (R.obj x).base ⟶ G.X), g • s.val = t.val →
          let u := χ.inv.app x ≫ (CartesianMonoidalCategory.lift g (ev x s)).left
          let a := (ModObj.smul (M := G.X) (X := X)).left
          let p := (CartesianMonoidalCategory.snd G.X X).left
          ∃ (ha : u ≫ a = f x t) (hp : u ≫ p = f x s),
            (c (𝟙 x) t t).hom ≫ (Scheme.Modules.pullbackCongr ha.symm).hom.app L.obj ≫
              (Scheme.Modules.pullbackComp u a).inv.app L.obj ≫
              (Scheme.Modules.pullback u).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp u p).hom.app L.obj ≫
              (Scheme.Modules.pullbackCongr hp).hom.app L.obj = (c (𝟙 x) s t).hom := by
  let : ModObj G.X (Over.mk X.hom) := act
  intro E Sec ev hev f M
  obtain ⟨g, hg, hcomp, hkeep, hchange⟩ := contact_torsor_gauge G R
  let U := R ⋙ Pseudofunctor.CoGrothendieck.forget _
  let P := fun {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y) =>
    s.val ≫ E.map (R.map k) = (R.map k).base ≫ t.val
  have hi (x) (s : Sec x) : P (𝟙 x) s s := by
    change s.val ≫ E.map (R.map (𝟙 x)) = U.map (𝟙 x) ≫ s.val
    rw [R.map_id, E.map_id, U.map_id, Category.id_comp]
    exact Category.comp_id s.val
  have hge {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y) :
      (show (R.obj x).base ⟶ G.X from g k s t) • ev x s = U.map k ≫ ev y t := by
    rw [hev, hev]
    exact contact_torsor_gauge_eval G (U.map k) ((torsorTotalSpace G).map (R.map k))
      (v x) (v y) (hv k) s.val t.val _ ((hg k s t _).mp rfl)
  let u := fun {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y) =>
    χ.inv.app x ≫ (CartesianMonoidalCategory.lift (g k s t) (ev x s)).left
  obtain ⟨c, hid, hc, hp, hu⟩ := contact_transition_system (Q := Q) Sec
    lin.pullbackIso.hom f u P hi
    (fun {x y} k s t => contact_label_endpoints k.base (χ.inv.app x) (χ.inv.app y)
      (U.map k) (χ.inv.naturality k) (ev x s) (ev y t) (g k s t) (hge k s t))
    (fun {x y z} k l s t w => contact_label_cocycle lin k.base (χ.inv.app x) (χ.inv.app y)
      (U.map k) (χ.inv.naturality k) (ev x s) (ev y t) (g k s t) (g l t w) (g (k ≫ l) s w)
      (hge k s t) (hcomp k l s t w))
    (fun {x y} k s t h => contact_label_unit lin (χ.inv.app x) (ev x s) _ (hkeep k s t h))
  refine ⟨c, hid, hc, hp, ?_⟩
  intro x s t m hm
  obtain rfl := hchange s t m hm
  exact hu x s t


end HodgeAtoms
