module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
public import Oka.AlgebraicGeometry.Modules.Coherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.gradedSheaf
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.semistableLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A homogeneous section restricts along the embedding by pulling back its section of
`𝒪(d)` on relative Proj. -/
@[no_expose] noncomputable def restrictedProjCoordinateSection {X Y : Scheme}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.relativeProjToBase = p)
    (W : Y.Opens) (d : ℕ) (s : Γ(A.X d, W)) :
    Γ((Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)), p ⁻¹ᵁ W) :=
  i.pullbackSectionsLE (A.relativeProjTwistingSheaf (d : ℤ))
    (A.relativeProjToBase ⁻¹ᵁ W) (p ⁻¹ᵁ W)
    (by rw [← Scheme.Hom.comp_preimage, hi])
    ((A.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W s)

/-- Homogeneous coordinate quotients on the affine opens of the base. The restriction
of each quotient piece is injective and sends the class of an ambient form to its
restriction to the embedded scheme. Thus the ideal is exactly the ideal of forms
vanishing on that scheme. -/
structure RelativeProjCoordinateQuotient {X Y : Scheme}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.relativeProjToBase = p) where
  ideal (W : Y.affineOpens) : HomogeneousIdeal (A.gradedSectionsGrading W.1)
  restrict (W : Y.affineOpens) (d : ℕ) :
    (ideal W).quotientGrading d ↪
      Γ((Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)), p ⁻¹ᵁ W.1)
  restrict_mk (W : Y.affineOpens) (d : ℕ) (s : Γ(A.X d, W.1)) :
    restrict W d ⟨Ideal.Quotient.mk (ideal W).toIdeal (DirectSum.of _ d s),
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (A.of_mem_gradedSectionsGrading d s)⟩ =
    restrictedProjCoordinateSection A i p hi W.1 d s

/-- A section has the specified character if its action and projection pullbacks
differ by the corresponding scalar on the inverse image of its domain. -/
def sectionCharacterEquation {P Y : Scheme} (a q : P ⟶ Y)
    (M : Y.Modules) (N : P.Modules)
    (f : (Scheme.Modules.pullback a).obj M ⟶ N)
    (g : (Scheme.Modules.pullback q).obj M ⟶ N)
    (W : Y.Opens) (c : Γ(P, q ⁻¹ᵁ W)) (s : Γ(M, W)) : Prop :=
  ∃ h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W,
    f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE M W (q ⁻¹ᵁ W) h s) =
      c • g.app (q ⁻¹ᵁ W) (q.pullbackSections M W s)

/-- The symmetric-power linearization, with both pullbacks compared inside the
symmetric power of the projection pullback. -/
def symmetricPowerCharacterEquation {P Y : Scheme} (a q : P ⟶ Y) (E : Y.Modules)
    (L : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (W : Y.Opens) (d : ℕ) (c : Γ(P, q ⁻¹ᵁ W))
    (s : Γ((SheafOfModules.symmetricPower Y.sheaf d).obj E, W)) : Prop :=
  sectionCharacterEquation a q _ _
    ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app E ≫
      (SheafOfModules.symmetricPower P.sheaf d).map L)
    ((Scheme.Modules.pullbackSymmetricPowerComparison q d).app E) W c s

/-- The regular function given by pulling a rank-one torus character back along a morphism. -/
def rankOneTorusCharacterOnOpen {R : Type} [CommRing R] {P : Scheme}
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
    (U : P.Opens) (b : ℤ) : Γ(P, U) :=
  let H := MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))
  let hG := TauCeti.DiagonalizableGroup.groupScheme_X_left R
    (TauCeti.SplitTorus.characterGroup (Fin 1))
  let χ : H := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 b)) 1
  P.presheaf.map U.leTop.op
    (g.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv χ))

/-- The symmetric-power character equation on a homogeneous section of the symmetric algebra. -/
def gradedSymmetricCharacterEquation {P Y : Scheme} (a q : P ⟶ Y)
    (D : QuasicoherentSheaf Y)
    (L : (Scheme.Modules.pullback a).obj D.obj ⟶ (Scheme.Modules.pullback q).obj D.obj)
    (W : Y.Opens) (d : ℕ) (c : Γ(P, q ⁻¹ᵁ W))
    (s : Γ(((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj D).obj.X d, W)) : Prop :=
  symmetricPowerCharacterEquation a q D.obj L W d c
    ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W s)

/-- The weight subspace of homogeneous sections of a linearized symmetric algebra,
tested by the character equation on the product with the group scheme. -/
def symmetricCoordinateWeight {S Y : Scheme} {G : Over S} [GrpObj G]
    (y : Y ⟶ S) [ModObj G (Over.mk y)] (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := G) y D.obj)
    (W : Y.Opens) (d : ℕ) (χ : Γ(G.left, ⊤)) :
    Set Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W) :=
  let P : Scheme := (G ⊗ Over.mk y).left
  let a : P ⟶ Y := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y))
  let q : P ⟶ Y := (Over.forget S).map (snd G (Over.mk y))
  let g : P ⟶ G.left := (Over.forget S).map (fst G (Over.mk y))
  let Liso : (Scheme.Modules.pullback a).obj D.obj ≅ (Scheme.Modules.pullback q).obj D.obj :=
    L.pullbackIso
  { s | gradedSymmetricCharacterEquation a q D Liso.hom W d
    (P.presheaf.map (q ⁻¹ᵁ W).leTop.op (g.appTop χ)) s }

/-- The image of the projective bundle of a quasi-coherent direct summand under
the map induced by the retraction. -/
def projectiveSummandRange {Y : Scheme} (E F : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent]
    (j : F ⟶ E) (π : E ⟶ F) (h : j ≫ π = 𝟙 F) : Set E.projectiveBundle :=
  let e : (Scheme.Modules.pullback (𝟙 Y)).obj E ≅ E :=
    (Scheme.Modules.pullbackId Y).app E
  letI : Epi π := SplitEpi.epi ⟨j, h⟩
  Set.range (Scheme.Modules.projectiveBundleMap (𝟙 Y) E F (e.hom ≫ π))

/-- The characters whose projective weight strata meet the image of a morphism into
a projective bundle of a linearized sheaf on a base with trivial action. -/
def projectiveWeightsOnImage {R : Type} [CommRing R] {X Y : Scheme}
    (y : Y ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk y)]
    (E : Y.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral
      (G := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) y E)
    (htriv : let G := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
      (Over.forget (Spec (CommRingCat.of R))).map (ModObj.smul (M := G) (X := Over.mk y)) =
        (Over.forget (Spec (CommRingCat.of R))).map (snd G (Over.mk y)))
    (i : X ⟶ E.projectiveBundle) : Set ℤ :=
  let weights := CharacterWeightDecomposition.ofLinearization y E L htriv
  let F (b : ℤ) : Y.Modules := (weights.summand b).toSheafOfModules
  { b | ∃ h : (F b).IsQuasicoherent,
      letI : (F b).IsQuasicoherent := h
      (Set.range i ∩ projectiveSummandRange E (F b) (weights.summand b).ι
        (weights.projection b) (weights.inclusion_projection b)).Nonempty }

/-- The coordinate inclusion is the subalgebra of invariant sections whose members come
from homogeneous sections of the ambient algebra by restriction along the immersion. -/
@[no_expose] def IsTwistedCoordinateInclusion {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p)
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (hi : i ≫ A.relativeProjToBase = p.left)
    (Q : RelativeProjCoordinateQuotient A i p.left hi)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (twistingIso : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d)
    (r : ℤ) (hr : r ∈ chamber.twists) {D : QuasiCoherentGradedAlgebra Y}
    (φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj) : Prop :=
  ∀ W : Y.affineOpens,
    ∃ j : D.obj.gradedSectionsGrading W.1 →ₐᵍ[Γ(Y, W.1)] (Q.ideal W).quotientGrading,
      Function.Injective j ∧ ∀ d : ℕ,
        let toQuotient (s : D.obj.gradedSectionsGrading W.1 d) :
            (Q.ideal W).quotientGrading d :=
          ⟨j s.1, j.map_mem s.2⟩
        let f (s : D.obj.gradedSectionsGrading W.1 d) :
            (chamber.invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 d :=
          ⟨CommMon.gradedSectionsGradedHom φ W.1 s.1,
            (CommMon.gradedSectionsGradedHom φ W.1).map_mem s.2⟩
        Set.range toQuotient =
          Set.range (fun s : {s : Γ(A.X d, W.1) // s ∈ weight W.1 d ((d : ℤ) * r)} =>
            (⟨Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of _ d s.1),
              TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
                (A.of_mem_gradedSectionsGrading d s.1)⟩ : (Q.ideal W).quotientGrading d)) ∧
        ∀ s : D.obj.gradedSectionsGrading W.1 d,
          chamber.sectionMap r hr W d (f s) =
            (twistingIso d).hom.app (p.left ⁻¹ᵁ W.1) (Q.restrict W d (toQuotient s))

/-- An isomorphism of relative Proj schemes is induced by a graded map if it agrees
with the induced maps of degree-zero localizations on the positive-degree basic opens. -/
@[no_expose] def IsCoordinateProjComparison {Y : Scheme}
    (D E : QuasiCoherentGradedAlgebra Y) (φ : D.obj ⟶ E.obj)
    (e : Over.mk E.obj.relativeProjToBase ≅ Over.mk D.obj.relativeProjToBase) : Prop :=
  ∀ (W : Y.AffineZariskiSite) (d : ℕ) (hd : 0 < d)
      (s : D.obj.gradedSectionsGrading W.toOpens d),
    let f := CommMon.gradedSectionsGradedHom φ W.toOpens
    Proj.awayι (E.obj.gradedSectionsGrading W.toOpens) (f s.1) (f.map_mem s.2) hd ≫
        colimit.ι E.obj.relativeProjGluingData.functor W ≫ e.hom.left =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s.1)) ≫
        Proj.awayι (D.obj.gradedSectionsGrading W.toOpens) s.1 s.2 hd ≫
        colimit.ι D.obj.relativeProjGluingData.functor W

/-- The normalized twists, with the middle value omitted in the singleton case. -/
def selectedCobordismTwists (m : ℕ) (a : Fin m → ℤ) : Set ℤ :=
  {r | ∃ i : Fin m, r = a i - 1 ∨ r = a i + 1 ∨ (1 < m ∧ r = a i)}

/-- Coordinate algebra, comparison and induced quotient for a single twist of a
relative GIT chamber on an embedded scheme. -/
structure RelativeGitCoordinateChamber
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p)
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) [IsClosedImmersion i] (hi : i ≫ A.relativeProjToBase = p.left)
    (coordinateQuotient : RelativeProjCoordinateQuotient A i p.left hi)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (twistingIso : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d)
    (r : ℤ) (hr : r ∈ chamber.twists) where
  coordinateAlgebra : QuasiCoherentGradedAlgebra Y
  coordinateMap :
    coordinateAlgebra.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj
  coordinateMap_spec :
    IsTwistedCoordinateInclusion chamber A i hi coordinateQuotient weight twistingIso r hr coordinateMap
  eventualComparison :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (d : ℕ), n₀ ≤ d → IsIso ((coordinateMap.hom).hom d)
  semistableLocus_eq_coordinate :
    (⨆ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d)
        (s : coordinateAlgebra.obj.gradedSectionsGrading W.1 d),
      (letI := isInvertible_lineBundleTensorPow chamber.lineBundle d;
       (TauCeti.tensorPow chamber.lineBundle.obj d).nonvanishingLocus
         (chamber.sectionMap r hr W d
           ⟨CommMon.gradedSectionsGradedHom coordinateMap W.1 s.1,
            (CommMon.gradedSectionsGradedHom coordinateMap W.1).map_mem s.2⟩))) =
      chamber.semistableLocus r hr
  relativeProjComparison :
    Over.mk ((chamber.invariantGradedAlgebra r hr).obj.relativeProjToBase) ≅
      Over.mk coordinateAlgebra.obj.relativeProjToBase
  relativeProjComparison_spec :
    IsCoordinateProjComparison (coordinateAlgebra) (chamber.invariantGradedAlgebra r hr)
      coordinateMap relativeProjComparison

/-- The chambers of an embedded scheme with the normalized list of twists. -/
structure EmbeddedRelativeGitChamberData
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) [IsClosedImmersion i] (hi : i ≫ A.relativeProjToBase = p.left)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (m : ℕ) (a : Fin m → ℤ) where
  rankingWeights_nonempty : 0 < m
  rankingWeights_strict : ∀ i j : Fin m, i < j → a i < a j
  rankingWeights_even : ∀ i : Fin m, ∃ k : ℤ, a i = 2 * k
  rankingWeights_gaps : ∀ i j : Fin m, i < j → 2 ≤ a j - a i
  chamber : RelativeGitChamber (x := x) (y := y) p
  coordinateQuotient : RelativeProjCoordinateQuotient A i p.left hi
  twistingIso (d : ℕ) : (Scheme.Modules.pullback i).obj
    (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d
  selectedTwists : chamber.twists = selectedCobordismTwists m a
  coordinateChamber (r : ℤ) (hr : r ∈ chamber.twists) :
    RelativeGitCoordinateChamber chamber A i hi coordinateQuotient weight twistingIso r hr

/-- The closed-subscheme quotient map is obtained by transporting the invariant-section
quotient along the comparison induced on relative Proj by the coordinate inclusion. -/
@[no_expose] def EmbeddedRelativeGitChamberData.coordinateQuotientMap
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y}
    {A : CommMon (GradedObject ℕ Y.Modules)} [∀ d, (A.X d).IsQuasicoherent]
    {i : X ⟶ A.relativeProj} [IsClosedImmersion i] {hi : i ≫ A.relativeProjToBase = p.left}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W)}
    {m : ℕ} {a : Fin m → ℤ}
    (c : EmbeddedRelativeGitChamberData x y p A i hi weight m a)
    (r : ℤ) (hr : r ∈ c.chamber.twists) :
    Over.mk ((c.chamber.semistableLocus r hr).ι ≫ p.left) ⟶
      Over.mk (c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase :=
  let q := c.chamber.quotient r hr
  let π : Over.mk ((c.chamber.semistableLocus r hr).ι ≫ p.left) ⟶
      Over.mk (c.chamber.invariantGradedAlgebra r hr).obj.relativeProjToBase := by
    unfold RelativeGitChamber.semistableLocus
    exact Over.homMk q.1.left q.2.1
  π ≫ (c.coordinateChamber r hr).relativeProjComparison.hom

/-- The coordinate chambers use the closed immersion of the compactified cobordism after
the equivariant quadratic Veronese embedding. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data"]
def RelativeGitChamberCoordinateData
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ) : Type 1 :=
  let C := data.nativeCompactification
  letI := C.actionVbar
  letI := C.actionX₂
  let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
    splitTorusOverSpecIso ℂ (Fin 1)
  let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
  haveI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
  let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
  let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  let L₂ := sym2Linearization (G := 𝐆) x₂ C.E C.linearization
  let weight (W : X₂.Opens) (d : ℕ) (b : ℤ) :=
    symmetricCoordinateWeight x₂ D₂ L₂ W d (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ b)
  let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
  let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
    C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
  let i : C.compactification.Xbar ⟶ A.relativeProj :=
    i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
  haveI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  haveI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  haveI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  haveI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  let fullWeights : Set ℤ := projectiveWeightsOnImage x₂ E₂ L₂ C.actionX₂_trivial i₂
  let rep : ∃ (F : Over 𝐒) (j : F ⟶ Over.mk v),
      IsClosedImmersion j.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ j = f := by
    obtain ⟨F, j, hclosed, _, _, _, _, hpoints⟩ :=
      @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
        ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
    exact ⟨F, j, hclosed, fun T => (hpoints T).2⟩
  let Z := schemeFixedLocus 𝐆 (Over.mk v) rep
  { c : Σ' hi : i ≫ A.relativeProjToBase = C.pi₂.left,
      EmbeddedRelativeGitChamberData C.compactification.p x₂ C.pi₂ A i hi weight m a //
    (Nonempty Z.left → Set.range a = Set.range (fun z : Z.left =>
      2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)) ∧
    (IsEmpty Z.left → m = 1) ∧
    (∀ b ∈ fullWeights, Even b) ∧
    (∀ b ∈ fullWeights, ∀ c ∈ fullWeights, b < c → 2 ≤ c - b) }

end

end HodgeAtoms
