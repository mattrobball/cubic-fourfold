module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.line_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cocycle_faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.unit_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cancel_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.paste_eq
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h

/-- A Cartesian square with a strict comparison cell, as a marked square. -/
private theorem exists_strictSquare {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {a : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {p : StackInGroupoids.Hom Y T}
    {c : k.vcomp f = p.vcomp a} (h : IsTwoCartesianWithCell f a k p (eqCell c)) :
    ∃ V : Square[Y.toSchPseudofunctor; k, p; f, a], cartesianSquareCell V = eqCell c := by
  obtain ⟨s, e, e₁, e₂, hc⟩ := h.exists_square
  let V := TwoCartesianSquareAt.mk s e e₁ e₂
  exact ⟨V, (cartesianSquareCell_eq_comm V).trans (eq_of_heq
    ((TwoCartesianSquareAt.comm_heq V).trans (by
      rw [show V.square = s from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact hc)))⟩

/-- The strict comparison cell of a marked square makes it Cartesian with that cell. -/
private theorem withCell_of_strictSquare {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {a : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {p : StackInGroupoids.Hom Y T}
    {c : k.vcomp f = p.vcomp a} (V : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hV : cartesianSquareCell V = eqCell c) : IsTwoCartesianWithCell f a k p (eqCell c) :=
  IsTwoCartesianWithCell.of_square V.square V.apex_eq V.fst_heq V.snd_heq
    ((TwoCartesianSquareAt.comm_heq V).symm.trans
      (heq_of_eq ((cartesianSquareCell_eq_comm V).symm.trans hV)))

private theorem shiftedLine_isIso {X Y : StackInGroupoids.{u}} (k : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : Mod[X]) (N : Mod[Y])
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (b : (modulePullback _ _ E[k,hX,hY]).obj M ≅ N) :
    IsIso (shiftedLinePullback E[k,hX,hY] M N b.hom) := by
  have := hM
  exact shiftedLinePullback_isIso_of_finiteLocallyFree E[k,hX,hY] M N b
    ⟨inferInstance, inferInstance⟩

private theorem transport_chase {D : Type*} [Category* D] {A B P Q U V : D}
    {z : A ⟶ B} {c : B ⟶ P} {b : P ⟶ U} {c' : A ⟶ Q} {b' : Q ⟶ U}
    {t : A ⟶ V} {t' : B ⟶ V} {d : V ⟶ U}
    (h : c ≫ b = t' ≫ d) (h' : c' ≫ b' = t ≫ d) (hz : z ≫ t' = t) :
    z ≫ c ≫ b = c' ≫ b' := by
  rw [h, h', ← hz, Category.assoc]

/-- On each face of the triple product, the comparison determined by the two
line comparisons reads as the identity after the outer line comparisons. -/
private theorem shiftedLine_transport
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {u₀ u₁ : StackInGroupoids.Hom Z X} {v₀ v₁ : StackInGroupoids.Hom W S}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    (D : Square[Z.toSchPseudofunctor; i, r; q, j])
    (V₀ : Square[Z.toSchPseudofunctor; u₀, r; f, v₀])
    (V₁ : Square[Z.toSchPseudofunctor; u₁, r; f, v₁])
    {p : k.vcomp f = q.vcomp g} {a : l.vcomp f = q.vcomp h} {d : i.vcomp q = r.vcomp j}
    {t₀ : u₀.vcomp f = r.vcomp v₀} {t₁ : u₁.vcomp f = r.vcomp v₁}
    (hP : cartesianSquareCell P = eqCell p) (hA : cartesianSquareCell A = eqCell a)
    (hD : cartesianSquareCell D = eqCell d)
    (hV₀ : cartesianSquareCell V₀ = eqCell t₀) (hV₁ : cartesianSquareCell V₁ = eqCell t₁)
    (cP : i.vcomp k = u₀) (bP : j.vcomp g = v₀) (cA : i.vcomp l = u₁) (bA : j.vcomp h = v₁)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r)
    (α : (K[k,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line) ≅
      (K[l,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line))
    (hα : α.hom ≫ shiftedLinePullback E[l,hX,hY] _ _
        (system.lineBaseChange A hX hS hY hT hf hq).hom =
      shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange P hX hS hY hT hf hq).hom) :
    (dmStackDerivedPullback i hY hZ).map α.hom ≫
        (dmEtaleDerivedTriangleComparison l i u₁ (eqToIso cA) hY hX hZ).hom.app _ ≫
        shiftedLinePullback E[u₁,hX,hZ] _ _ (system.lineBaseChange V₁ hX hS hZ hW hf hr).hom =
      (dmEtaleDerivedTriangleComparison k i u₀ (eqToIso cP) hY hX hZ).hom.app _ ≫
        shiftedLinePullback E[u₀,hX,hZ] _ _
          (system.lineBaseChange V₀ hX hS hZ hW hf hr).hom := by
  have h₁ := nodalShiftedLine_face A D V₁ cA bA hA hD hV₁ system hX hS hY hT hZ hW hf hq hr
  have h₀ := nodalShiftedLine_face P D V₀ cP bP hP hD hV₀ system hX hS hY hT hZ hW hf hq hr
  have hz := ((dmStackDerivedPullback i hY hZ).map_comp _ _).symm.trans
    (congrArg (dmStackDerivedPullback i hY hZ).map hα)
  exact transport_chase h₁ h₀ hz

/-- The comparison of shifted dualizing lines along two strict squares over the
same map satisfies the cocycle law on a strict triple product. -/
theorem nodalShiftedLine_strictCocycle
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i₀ i₁ i₂ : StackInGroupoids.Hom Z Y} {j₀ j₁ j₂ : StackInGroupoids.Hom W T}
    {u₀ u₁ u₂ : StackInGroupoids.Hom Z X} {v₀ v₁ v₂ : StackInGroupoids.Hom W S}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    {p : k.vcomp f = q.vcomp g} {a : l.vcomp f = q.vcomp h}
    (hP : cartesianSquareCell P = eqCell p) (hA : cartesianSquareCell A = eqCell a)
    (d₀ : i₀.vcomp q = r.vcomp j₀) (t₀ : u₀.vcomp f = r.vcomp v₀)
    (d₁ : i₁.vcomp q = r.vcomp j₁) (t₁ : u₁.vcomp f = r.vcomp v₁)
    (d₂ : i₂.vcomp q = r.vcomp j₂) (t₂ : u₂.vcomp f = r.vcomp v₂)
    (hv₀ : IsTwoCartesianWithCell f v₀ u₀ r (eqCell t₀))
    (cP₀ : i₀.vcomp k = u₀) (bP₀ : j₀.vcomp g = v₀)
    (cA₀ : i₀.vcomp l = u₁) (bA₀ : j₀.vcomp h = v₁)
    (cP₁ : i₁.vcomp k = u₀) (bP₁ : j₁.vcomp g = v₀)
    (cA₁ : i₁.vcomp l = u₂) (bA₁ : j₁.vcomp h = v₂)
    (cP₂ : i₂.vcomp k = u₁) (bP₂ : j₂.vcomp g = v₁)
    (cA₂ : i₂.vcomp l = u₂) (bA₂ : j₂.vcomp h = v₂)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r)
    (α : (K[k,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line) ≅
      (K[l,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line))
    (hα : α.hom ≫ shiftedLinePullback E[l,hX,hY] _ _
        (system.lineBaseChange A hX hS hY hT hf hq).hom =
      shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange P hX hS hY hT hf hq).hom) :
    (dmStackDerivedPullback i₁ hY hZ).mapIso α =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
        (cP₁.trans cP₀.symm) (cA₀.trans cP₂.symm) (cA₂.trans cA₁.symm) _ α := by
  have hp := withCell_of_strictSquare P hP
  have ha := withCell_of_strictSquare A hA
  have hd₀ := withCell_cancel_eq p t₀ d₀ cP₀ bP₀ hp hv₀
  have hd₁ := withCell_cancel_eq p t₀ d₁ cP₁ bP₁ hp hv₀
  have hv₁ := withCell_paste_eq a t₁ d₀ cA₀ bA₀ ha hd₀
  have hd₂ := withCell_cancel_eq p t₁ d₂ cP₂ bP₂ hp hv₁
  have hv₂ := withCell_paste_eq a t₂ d₁ cA₁ bA₁ ha hd₁
  obtain ⟨D₀, hD₀⟩ := exists_strictSquare hd₀
  obtain ⟨D₁, hD₁⟩ := exists_strictSquare hd₁
  obtain ⟨D₂, hD₂⟩ := exists_strictSquare hd₂
  obtain ⟨V₀, hV₀⟩ := exists_strictSquare hv₀
  obtain ⟨V₁, hV₁⟩ := exists_strictSquare hv₁
  obtain ⟨V₂, hV₂⟩ := exists_strictSquare hv₂
  have hi := (system.descent f hX hS hf).data.invertible
  have := shiftedLine_isIso u₂ hX hZ _ _ hi (system.lineBaseChange V₂ hX hS hZ hW hf hr)
  have h₀ := shiftedLine_transport P A D₀ V₀ V₁ hP hA hD₀ hV₀ hV₁ cP₀ bP₀ cA₀ bA₀
    system hX hS hY hT hZ hW hf hq hr α hα
  have h₁ := shiftedLine_transport P A D₁ V₀ V₂ hP hA hD₁ hV₀ hV₂ cP₁ bP₁ cA₁ bA₁
    system hX hS hY hT hZ hW hf hq hr α hα
  have h₂ := shiftedLine_transport P A D₂ V₁ V₂ hP hA hD₂ hV₁ hV₂ cP₂ bP₂ cA₂ bA₂
    system hX hS hY hT hZ hW hf hq hr α hα
  exact dmDerivedCocycleIso_of_faces hX hY hZ (cP₁.trans cP₀.symm) (cA₀.trans cP₂.symm)
    (cA₂.trans cA₁.symm) cP₀ cP₁ cA₀ cP₂ cA₂ cA₁ _ α
    (shiftedLinePullback E[u₀,hX,hZ] _ _ (system.lineBaseChange V₀ hX hS hZ hW hf hr).hom)
    (shiftedLinePullback E[u₁,hX,hZ] _ _ (system.lineBaseChange V₁ hX hS hZ hW hf hr).hom)
    (shiftedLinePullback E[u₂,hX,hZ] _ _ (system.lineBaseChange V₂ hX hS hZ hW hf hr).hom)
    (𝟙 _) (𝟙 _) (𝟙 _) (Category.comp_id _)
    (h₀.trans (congrArg _ (Category.comp_id _).symm))
    (h₁.trans (congrArg _ (Category.comp_id _).symm))
    (h₂.trans (congrArg _ (Category.comp_id _).symm))

/-- The comparison of shifted dualizing lines along two strict squares over the
same map satisfies the unit law on a common strict section. -/
theorem nodalShiftedLine_strictUnit
    {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom X Y} {j : StackInGroupoids.Hom S T}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    {p : k.vcomp f = q.vcomp g} {a : l.vcomp f = q.vcomp h}
    (hP : cartesianSquareCell P = eqCell p) (hA : cartesianSquareCell A = eqCell a)
    (d : i.vcomp q = f.vcomp j)
    (cP : i.vcomp k = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (cA : i.vcomp l = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (bP : j.vcomp g = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (bA : j.vcomp h = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (α : (K[k,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line) ≅
      (K[l,hX,hY]).obj ((Shift[X]).obj (system.descent f hX hS hf).data.line))
    (hα : α.hom ≫ shiftedLinePullback E[l,hX,hY] _ _
        (system.lineBaseChange A hX hS hY hT hf hq).hom =
      shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange P hX hS hY hT hf hq).hom) :
    (dmStackDerivedPullback i hY hX).mapIso α =
      dmDerivedUnitIso hX hY inferInstance inferInstance cP cA _ := by
  let ix := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let is₀ := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
  have es : ix.vcomp f = f.vcomp is₀ :=
    (Category.id_comp (obj := StackInGroupoids.{u}) f).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) f).symm
  have hv : IsTwoCartesianWithCell f is₀ ix f (eqCell es) := by
    rw [← unitors_eqToIso (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor) f es]
    exact isTwoCartesianWithCell_identity f
  have hd := withCell_cancel_eq p es d cP bP (withCell_of_strictSquare P hP) hv
  obtain ⟨V, hV⟩ := exists_strictSquare hv
  obtain ⟨D, hD⟩ := exists_strictSquare hd
  have hi := (system.descent f hX hS hf).data.invertible
  have := shiftedLine_isIso ix hX hX _ _ hi (system.lineBaseChange V hX hS hX hS hf hf)
  exact dmDerivedUnitIso_of_face hX hY cP cA _ α
    (shiftedLinePullback E[ix,hX,hX] _ _ (system.lineBaseChange V hX hS hX hS hf hf).hom)
    (shiftedLine_transport P A D V V hP hA hD hV hV cP bP cA bA
      system hX hS hY hT hX hS hf hq hf α hα)

end HodgeAtoms
