module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Sites.Abelian
public import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.NoetherianSpaces
public import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpacesCoefficientUniverse
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SpacesEtaleModelPerfect
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleLimitColimitSheaf
public import StacksFrontier.CategoryTheory.Sites.Pretopology.AsSmallSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionCohomologySingle
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.RestrictionUnivLE

public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u w

namespace HodgeAtoms.Flasque

/-- A sheaf of objects is flasque on a site if every restriction morphism is an
epimorphism. -/
def IsFlasqueSheaf {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] (F : Sheaf J A) : Prop :=
  ∀ {U V : Cᵒᵖ} (i : U ⟶ V), Epi (F.obj.map i)

/-- Restriction morphisms of a flasque sheaf are epimorphisms. -/
theorem IsFlasqueSheaf.epi {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] {F : Sheaf J A} (h : IsFlasqueSheaf F)
    {U V : Cᵒᵖ} (i : U ⟶ V) : Epi (F.obj.map i) := h i

/-- A sheaf is flasque exactly when all its restriction morphisms are epimorphisms. -/
theorem isFlasqueSheaf_iff {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] (F : Sheaf J A) :
    IsFlasqueSheaf F ↔ ∀ {U V : Cᵒᵖ} (i : U ⟶ V), Epi (F.obj.map i) :=
  Iff.rfl

/-- On the open-cover site of a topological space, being flasque on the site is the
same as Mathlib's flasque condition on the underlying presheaf. -/
theorem flasqueSheaf_iff_topCat {T : Type u} [TopologicalSpace T] {A : Type*} [Category* A]
    (F : Sheaf (Opens.grothendieckTopology T) A) :
    IsFlasqueSheaf F ↔ TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj := by
  constructor
  · intro h; exact ⟨fun {U V} i => h i⟩
  · intro h U V i; exact h.epi i

/-- A sheaf pushforward along a continuous functor of sites preserves flasqueness. -/
theorem flasqueSheaf_sheafPushforwardContinuous
    {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} (G : C ⥤ D) [G.IsContinuous J K]
    {A : Type*} [Category* A] (F : Sheaf K A) (hF : IsFlasqueSheaf F) :
    IsFlasqueSheaf (G.sheafPushforwardContinuous A J K |>.obj F) := by
  refine (isFlasqueSheaf_iff _).2 ?_
  intro U V i
  rw [CategoryTheory.Functor.sheafPushforwardContinuous_obj_obj_map]
  exact hF.epi ((G.map i.unop).op)

/-- Surjectivity of a map of sheaves of abelian groups is invariant under an equality
of objects of the site. -/
theorem surjective_app_of_eq_obj {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G : Sheaf J AddCommGrpCat.{w}} (q : F ⟶ G) {U V : Cᵒᵖ} (h : U = V)
    (H : Function.Surjective (q.hom.app U)) : Function.Surjective (q.hom.app V) := by
  cases h
  exact H

/-- Epimorphisms are invariant under commutative squares whose vertical maps are
isomorphisms. -/
theorem epi_iff_of_isIso_comm {C : Type*} [Category* C] {A B A' B' : C}
    (f : A ⟶ B) (g : A' ⟶ B') (e1 : A ≅ A') (e2 : B ≅ B')
    (h : e1.hom ≫ g = f ≫ e2.hom) : Epi f ↔ Epi g := by
  constructor
  · intro hf
    have h1 : Epi (e1.hom ≫ g) := by
      rw [h]
      infer_instance
    exact (CategoryTheory.epi_comp_iff_of_epi e1.hom g).mp h1
  · intro hg
    have h2 : Epi (f ≫ e2.hom) := by
      rw [← h]
      infer_instance
    exact (CategoryTheory.epi_comp_iff_of_isIso f e2.hom).mp h2

/-- For a short exact sequence of abelian sheaves on the open-cover site of a
topological space in `Type u`, with coefficient universe `u + 1`: if the first two
terms are flasque, then the map to the third term is surjective on sections over
every open, and the third term is flasque. -/
theorem flasqueSheaf_shortExact_sections_and_cokernel
    {T : Type u} [TopologicalSpace T]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u+1}))
    (hS : S.ShortExact)
    (h1 : IsFlasqueSheaf S.X₁) (h2 : IsFlasqueSheaf S.X₂) :
    (∀ U : (Opens T)ᵒᵖ, Function.Surjective (S.g.hom.app U)) ∧
      IsFlasqueSheaf S.X₃ := by
  let T' : Type (u+1) := ULift.{u+1} T
  let JT' := Opens.grothendieckTopology T'
  let JT := Opens.grothendieckTopology T
  let A := AddCommGrpCat.{u+1}
  letI : HasSheafify JT A :=
    Stacks.Topology.hasSheafify_opens.{u+1, u} (TopCat.of T)
  letI : HasSheafify JT' A :=
    Stacks.Topology.hasSheafify_opens.{u+1, u+1} (TopCat.of T')
  letI : Abelian (Sheaf JT A) := CategoryTheory.sheafIsAbelian
  letI : Abelian (Sheaf JT' A) := CategoryTheory.sheafIsAbelian
  let e : Opens T' ≃o Opens T := Stacks.CohomologyVanishing.uliftOpensOrderIso T
  have hDense : e.equivalence.functor.IsDenseSubsite JT' JT :=
    Stacks.CohomologyVanishing.isDenseSubsite_of_opensOrderIso e
  letI : e.equivalence.functor.IsDenseSubsite JT' JT := hDense
  let E : Sheaf JT' A ≌ Sheaf JT A :=
    Stacks.CohomologyVanishing.sheafEquivOfOpensOrderIso e hDense
  have hEinv : E.inverse =
      e.equivalence.functor.sheafPushforwardContinuous A JT' JT := by
    change (Functor.IsDenseSubsite.sheafEquiv JT' JT e.equivalence.functor A).inverse = _
    rw [CategoryTheory.Functor.IsDenseSubsite.sheafEquiv_inverse]
  obtain ⟨hAdd, hLim, hColim⟩ :=
    Stacks.AlgebraicGeometry.Space.exact_functor_of_equivalence E.symm
  letI : E.inverse.Additive := hAdd
  letI : Limits.PreservesFiniteLimits E.inverse := hLim
  letI : Limits.PreservesFiniteColimits E.inverse := hColim
  let Tseq : ShortComplex (Sheaf JT' A) := S.map E.inverse
  have hTseq : Tseq.ShortExact := hS.map_of_exact E.inverse
  have hT1 : IsFlasqueSheaf Tseq.X₁ := by
    change IsFlasqueSheaf (E.inverse.obj S.X₁)
    rw [hEinv]
    exact flasqueSheaf_sheafPushforwardContinuous e.equivalence.functor S.X₁ h1
  have hT2 : IsFlasqueSheaf Tseq.X₂ := by
    change IsFlasqueSheaf (E.inverse.obj S.X₂)
    rw [hEinv]
    exact flasqueSheaf_sheafPushforwardContinuous e.equivalence.functor S.X₂ h2
  letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T') Tseq.X₁.obj :=
    (flasqueSheaf_iff_topCat Tseq.X₁).1 hT1
  letI : TopCat.Presheaf.IsFlasque (X := TopCat.of T') Tseq.X₂.obj :=
    (flasqueSheaf_iff_topCat Tseq.X₂).1 hT2
  have hSurj' : ∀ U : (Opens T')ᵒᵖ, Function.Surjective (Tseq.g.hom.app U) := by
    intro U
    have hEpi : Epi (Tseq.g.hom.app U) := by
      have := TopCat.Sheaf.IsFlasque.epi_of_shortExact
        (X := TopCat.of T') (U := U.unop) (S := Tseq) hTseq
      simpa using this
    exact (AddCommGrpCat.epi_iff_surjective _).mp hEpi
  have hT3 : IsFlasqueSheaf Tseq.X₃ := by
    have hpre : TopCat.Presheaf.IsFlasque (X := TopCat.of T') Tseq.X₃.obj :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hTseq
    intro U V i
    exact hpre.epi i
  constructor
  · intro U
    let W : Opens T := U.unop
    let V : Opens T' := e.symm W
    have hV : e.equivalence.functor.obj V = W := by
      change e (e.symm W) = W
      exact e.apply_symm_apply W
    have h := hSurj' (op V)
    have hsurj_push : Function.Surjective ((E.inverse.map S.g).hom.app (op V)) := by
      change Function.Surjective (Tseq.g.hom.app (op V))
      exact h
    rw [hEinv] at hsurj_push
    rw [CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app] at hsurj_push
    have hsurj_S : Function.Surjective (S.g.hom.app (op (e.equivalence.functor.obj V))) :=
      hsurj_push
    have hobj : op (e.equivalence.functor.obj V) = U := by
      change op (e (e.symm U.unop)) = U
      simp only [e.apply_symm_apply]
    exact surjective_app_of_eq_obj S.g hobj hsurj_S
  · intro U V i
    have hT3push : IsFlasqueSheaf (E.inverse.obj S.X₃) := by
      change IsFlasqueSheaf Tseq.X₃
      exact hT3
    rw [hEinv] at hT3push
    cases U with
    | op U0 =>
      cases V with
      | op V0 =>
        let U' : (Opens T')ᵒᵖ := op (e.symm U0)
        let V' : (Opens T')ᵒᵖ := op (e.symm V0)
        let i' : U' ⟶ V' := (e.equivalence.inverse.map i.unop).op
        have hh := hT3push i'
        rw [CategoryTheory.Functor.sheafPushforwardContinuous_obj_obj_map] at hh
        have hU : e.equivalence.functor.obj (e.equivalence.inverse.obj U0) = U0 := by
          change e (e.symm U0) = U0
          exact e.apply_symm_apply U0
        have hV : e.equivalence.functor.obj (e.equivalence.inverse.obj V0) = V0 := by
          change e (e.symm V0) = V0
          exact e.apply_symm_apply V0
        let e1 : (op (e.equivalence.functor.obj (e.equivalence.inverse.obj U0)) : (Opens T)ᵒᵖ) ≅ op U0 :=
          eqToIso (congrArg op hU)
        let e2 : (op (e.equivalence.functor.obj (e.equivalence.inverse.obj V0)) : (Opens T)ᵒᵖ) ≅ op V0 :=
          eqToIso (congrArg op hV)
        have hcomm : e1.hom ≫ i =
            (e.equivalence.functor.map (e.equivalence.inverse.map i.unop)).op ≫ e2.hom :=
          Subsingleton.elim _ _
        let e1' := S.X₃.obj.mapIso e1
        let e2' := S.X₃.obj.mapIso e2
        have hsquare : e1'.hom ≫ S.X₃.obj.map i =
            S.X₃.obj.map ((e.equivalence.functor.map (e.equivalence.inverse.map i.unop)).op) ≫ e2'.hom := by
          change S.X₃.obj.map e1.hom ≫ S.X₃.obj.map i =
            S.X₃.obj.map ((e.equivalence.functor.map (e.equivalence.inverse.map i.unop)).op) ≫
              S.X₃.obj.map e2.hom
          rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
        exact (epi_iff_of_isIso_comm _ _ e1' e2' hsquare).mp hh

end HodgeAtoms.Flasque
