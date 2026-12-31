module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_cells

public section

universe u v w u' v'

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Two naturality squares pasted along composition comparisons. -/
private theorem compSquare_diagram {E : Type*} [Category* E]
    {x x' y y' v v' w w' z z' : E}
    {Nη : x ⟶ y} {Nθ : x' ⟶ y'} {e : x ⟶ x'} {k : y ⟶ y'} {c : y ⟶ z} (c' : y' ≅ z')
    {a : x ⟶ v} {a' : x' ⟶ v'} {p₀ : v ⟶ w} {p : v' ⟶ w'} {q₀ : w ⟶ z} {q : w' ⟶ z'}
    {e' : v ⟶ v'} {r : w ⟶ w'} {t : z ⟶ z'}
    (h₁ : Nθ ≫ c'.hom = a' ≫ p ≫ q) (h₂ : Nη ≫ c = a ≫ p₀ ≫ q₀) (h₃ : e ≫ a' = a ≫ e')
    (h₄ : e' ≫ p = p₀ ≫ r) (h₅ : r ≫ q = q₀ ≫ t) (h₆ : k ≫ c'.hom = c ≫ t) :
    e ≫ Nθ = Nη ≫ k := by
  rw [← cancel_mono c'.hom, Category.assoc, Category.assoc, h₁, h₆, reassoc_of% h₃,
    reassoc_of% h₄, h₅, reassoc_of% h₂]

section Composite

variable {B : Type*} [Category B] {F G : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}

private theorem strongTrans_naturality_comp_app (η : Pseudofunctor.StrongTrans F G)
    {a b c : LocallyDiscrete B} (f : a ⟶ b) (g : b ⟶ c) (z : F.obj a) :
    (η.naturality (f ≫ g)).hom.toNatTrans.app z ≫
        (G.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj z) =
      (η.app c).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app z) ≫
        (η.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj z) ≫
        (G.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app z) :=
  (congrArg (fun k => k.toNatTrans.app z) (η.naturality_comp f g)).trans
    (compSquare_drop_id _ _ _)

/-- A family of 2-morphisms between the components of two strong transformations is natural at
`f`, componentwise. -/
private def IsNaturalAt (η θ : Pseudofunctor.StrongTrans F G) (e : ∀ X, η.app X ⟶ θ.app X)
    {a b : LocallyDiscrete B} (f : a ⟶ b) : Prop :=
  ∀ z : F.obj a, (e b).toNatTrans.app ((F.map f).toFunctor.obj z) ≫
      (θ.naturality f).hom.toNatTrans.app z =
    (η.naturality f).hom.toNatTrans.app z ≫
      (G.map f).toFunctor.map ((e a).toNatTrans.app z)

private theorem IsNaturalAt.comp {η θ : Pseudofunctor.StrongTrans F G}
    {e : ∀ X, η.app X ⟶ θ.app X} {a b c : LocallyDiscrete B} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsNaturalAt η θ e f) (hg : IsNaturalAt η θ e g) : IsNaturalAt η θ e (f ≫ g) := by
  intro z
  exact compSquare_diagram
    ((Cat.Hom.toNatIso (G.mapComp f g)).app ((θ.app a).toFunctor.obj z))
    (strongTrans_naturality_comp_app θ f g z) (strongTrans_naturality_comp_app η f g z)
    ((e c).toNatTrans.naturality ((F.mapComp f g).hom.toNatTrans.app z)).symm
    (hg ((F.map f).toFunctor.obj z))
    (((G.map g).toFunctor.map_comp _ _).symm.trans
      ((congrArg (G.map g).toFunctor.map (hf z)).trans ((G.map g).toFunctor.map_comp _ _)))
    ((G.mapComp f g).hom.toNatTrans.naturality ((e a).toNatTrans.app z))

end Composite

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})
  {P Q : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids R))}
  {hP : P.Transition} {hQ : Q.Transition}

/-- Two morphisms of diagrams over the scalar category are isomorphic when their pure
restrictions are isomorphic by an invertible monoidal modification compatible with the
naturality at every scalar. -/
@[blueprint "scalar_isomorphic_of_pure"]
theorem isIsomorphic_of_pure (f g : P.Hom Q hP hQ)
    (e : Pseudofunctor.StrongTrans.Modification
      (f.reindex (multiplicativeScalarRestrictionSection R).toFunctor).toStrongTrans
      (g.reindex (multiplicativeScalarRestrictionSection R).toFunctor).toStrongTrans)
    (hiso : ∀ X, IsIso (e.app X))
    (hmon : ∀ X,
      letI := (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).monoidal X
      letI := (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor).monoidal X
      letI := (P.reindex (multiplicativeScalarRestrictionSection R).toFunctor).symmetric X
      letI := (Q.reindex (multiplicativeScalarRestrictionSection R).toFunctor).symmetric X
      letI := (f.reindex (multiplicativeScalarRestrictionSection R).toFunctor).braided X
      letI := (g.reindex (multiplicativeScalarRestrictionSection R).toFunctor).braided X
      NatTrans.IsMonoidal (e.app X).toNatTrans)
    (hscal : ∀ (b : Cᵒᵖ) (s : R.obj b)
      (x : P.diagram.obj ⟨(multiplicativeScalarRestrictionSection R).toFunctor.obj b⟩),
      (e.app ⟨b⟩).toNatTrans.app
          ((P.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
              (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
            (Grothendieck.ι (scalarMonoids R) b).map
              (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                s)).toLoc).toFunctor.obj x) ≫
        (g.toStrongTrans.naturality
          (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
              (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
            (Grothendieck.ι (scalarMonoids R) b).map
              (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                s)).toLoc).hom.toNatTrans.app x =
      (f.toStrongTrans.naturality
          (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
              (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
            (Grothendieck.ι (scalarMonoids R) b).map
              (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                s)).toLoc).hom.toNatTrans.app x ≫
        (Q.diagram.map (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
              (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
            (Grothendieck.ι (scalarMonoids R) b).map
              (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from
                s)).toLoc).toFunctor.map ((e.app ⟨b⟩).toNatTrans.app x)) :
    f.IsIsomorphic g := by
  let e' : ∀ X, f.toStrongTrans.app X ⟶ g.toStrongTrans.app X := fun X => e.app ⟨X.as.base⟩
  have hpure : ∀ {b c : Cᵒᵖ} (h : b ⟶ c), IsNaturalAt f.toStrongTrans g.toStrongTrans e'
      ((multiplicativeScalarRestrictionSection R).toFunctor.map h).toLoc := fun h z =>
    congrArg (fun k => k.toNatTrans.app z) (e.naturality h.toLoc)
  have hall : ∀ {X Y : LocallyDiscrete (Grothendieck (scalarMonoids R))} (φ : X ⟶ Y),
      IsNaturalAt f.toStrongTrans g.toStrongTrans e' φ := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨φ⟩
    have h : IsNaturalAt f.toStrongTrans g.toStrongTrans e'
        ((multiplicativeScalarRestrictionSection R).toFunctor.map φ.base ≫
          (Grothendieck.ι (scalarMonoids R) Y.base).map
            (show SingleObj.star (R.obj Y.base) ⟶ SingleObj.star (R.obj Y.base) from
              φ.fiber)).toLoc :=
      IsNaturalAt.comp (hpure φ.base) (hscal Y.base φ.fiber)
    exact Eq.mp (congrArg (fun ψ : (multiplicativeScalarRestrictionSection R).toFunctor.obj X.base ⟶
        (multiplicativeScalarRestrictionSection R).toFunctor.obj Y.base =>
      IsNaturalAt f.toStrongTrans g.toStrongTrans e' ψ.toLoc)
      (scalarHom_factor R (b := X.base) (c := Y.base) φ)) h
  refine ⟨{ app := e', naturality := fun φ => ?_ }, fun X => hiso ⟨X.as.base⟩,
    fun X => hmon ⟨X.as.base⟩⟩
  apply Cat.Hom₂.ext
  ext z
  exact hall φ z

end HodgeAtoms.Stack
