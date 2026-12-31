module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack.StackBigFlatSite

/-- Factor an arrow in the total category of a groupoid-valued pseudofunctor through another
arrow over a prescribed base map. -/
theorem factor_over (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    {W Y Z : Pseudofunctor.CoGrothendieck X} (a : W ⟶ Z) (g : Y ⟶ Z)
    (f : W.base ⟶ Y.base) (h : f ≫ g.base = a.base) :
    ∃ b : W ⟶ Y, b.base = f ∧ b ≫ g = a := by
  let := hX W.base
  let k := (X.map f.op.toLoc).toFunctor.map g.fiber
  let t := (X.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
  have e : (X.map a.base.op.toLoc).toFunctor.obj Z.fiber =
      (X.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
  let b : W ⟶ Y := ⟨f, a.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
  refine ⟨b, rfl, ?_⟩
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
  dsimp [b, k, t]
  simp

/-- Pulling a sieve back along an arrow in the total category and pushing forward to schemes
is pulling back the pushed-forward sieve along the base map. -/
theorem forget_pullback_pushforward (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    {Y Z : Pseudofunctor.CoGrothendieck X} (a : Y ⟶ Z) (S : Sieve Z) :
    (S.pullback a).functorPushforward (Pseudofunctor.CoGrothendieck.forget X) =
      (S.functorPushforward (Pseudofunctor.CoGrothendieck.forget X)).pullback a.base := by
  apply le_antisymm
  · rintro T f ⟨W, b, c, hb, rfl⟩
    refine ⟨W, b ≫ a, c, hb, ?_⟩
    change (c ≫ b.base) ≫ a.base = c ≫ (b.base ≫ a.base)
    exact Category.assoc _ _ _
  · rintro T f ⟨V, g, c, hg, he⟩
    let W : Pseudofunctor.CoGrothendieck X :=
      ⟨T, (X.map f.op.toLoc).toFunctor.obj Y.fiber⟩
    let b : W ⟶ Y := ⟨f, 𝟙 _⟩
    obtain ⟨d, hd, hdg⟩ := factor_over X hX (b ≫ a) g c he.symm
    refine ⟨W, b, 𝟙 T, ?_, by change f = 𝟙 T ≫ f; simp only [Category.id_comp]⟩
    change S (b ≫ a)
    rw [← hdg]
    exact S.downward_closed hg d

/-- The forgetful functor from the total category of a groupoid-valued pseudofunctor preserves
compatible families for a topology on schemes, for sheaves in any universe. -/
theorem forget_compatiblePreserving.{w} (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    (J : GrothendieckTopology Scheme.{u}) :
    CompatiblePreserving.{w} J (Pseudofunctor.CoGrothendieck.forget X) := by
  constructor
  intro P Z R x hx Y₁ Y₂ T f₁ f₂ g₁ g₂ hg₁ hg₂ he
  let W : Pseudofunctor.CoGrothendieck X :=
    ⟨T, (X.map f₁.op.toLoc).toFunctor.obj Y₁.fiber⟩
  let b₁ : W ⟶ Y₁ := ⟨f₁, 𝟙 _⟩
  obtain ⟨b₂, hb₂, hb⟩ := factor_over X hX (b₁ ≫ g₁) g₂ f₂ he.symm
  have hh := hx b₁ b₂ hg₁ hg₂ hb.symm
  change P.obj.map b₁.base.op (x g₁ hg₁) = P.obj.map b₂.base.op (x g₂ hg₂) at hh
  dsimp [W, b₁] at hh
  rw [hb₂] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- For a contravariant pseudofunctor `X` on schemes with groupoid fibres, the forgetful
functor from the CoGrothendieck construction is continuous from
`(Pseudofunctor.CoGrothendieck.forget X).restrictedTopology J` to `J`. This is the coarsest
topology containing the sieves whose images under the forgetful functor generate a sieve
covering for `J`. -/
private theorem forget_isContinuous (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    (J : GrothendieckTopology Scheme.{u}) :
    (Pseudofunctor.CoGrothendieck.forget X).IsContinuous
      ((Pseudofunctor.CoGrothendieck.forget X).restrictedTopology J) J := by
  let F := Pseudofunctor.CoGrothendieck.forget X
  have hc : CompatiblePreserving.{u + 1} J F := forget_compatiblePreserving X hX J
  constructor
  intro P
  change Presieve.IsSheaf (Precoverage.comap F J.toPrecoverage).toGrothendieck (F.op ⋙ P.obj)
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro Z Y a R hR
  have hcover : ((Sieve.generate R).pullback a).functorPushforward F ∈ J Y.base := by
    rw [forget_pullback_pushforward X hX]
    apply J.pullback_stable
    simpa only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
      Sieve.generate_map_eq_functorPushforward, F, Pseudofunctor.CoGrothendieck.forget_obj] using hR
  intro x hx
  have H := (isSheaf_iff_isSheaf_of_type _ _).mp P.property _ hcover
  refine ⟨H.amalgamate (x.functorPushforward F) (hx.functorPushforward hc), ?_, ?_⟩
  · intro V f hf
    exact (H.isAmalgamation (hx.functorPushforward hc) (F.map f) _).trans
      (hc.apply_map P hx hf)
  · intro y hy
    apply H.isSeparatedFor.ext
    rintro T f ⟨V, g, c, hg, rfl⟩
    have hm := H.isAmalgamation (hx.functorPushforward hc) (F.map g)
      (Presieve.image_mem_functorPushforward F _ hg)
    rw [hc.apply_map P hx hg] at hm
    have hh := congrArg (P.obj.map c.op) ((hy g hg).trans hm.symm)
    change P.obj.map c.op (P.obj.map (F.map g).op y) = _ at hh
    change P.obj.map (c ≫ F.map g).op y = _
    simpa only [op_comp, Functor.map_comp, types_comp_apply] using hh

/-- For a pseudofunctor `X` on all schemes with groupoid fibres, on the big fppf site of `X`
(pairs `(T, x)` with `x ∈ X(T)`, covers those whose underlying family of schemes is an fppf
cover) the presheaf `(T, x) ↦ Γ(T, 𝒪_T)` is a sheaf. -/
@[blueprint "def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf"]
theorem structurePresheaf_isSheaf (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X) :
    Presheaf.IsSheaf ((Pseudofunctor.CoGrothendieck.forget X).restrictedTopology
      Scheme.fppfTopology)
      ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ Scheme.Γ) := by
  let := forget_isContinuous X hX Scheme.fppfTopology
  exact (Pseudofunctor.CoGrothendieck.forget X).op_comp_isSheaf_of_isSheaf _ _ _
    (GrothendieckTopology.isSheaf_Γ Scheme.fppfTopology)

end HodgeAtoms.Stack.StackBigFlatSite
