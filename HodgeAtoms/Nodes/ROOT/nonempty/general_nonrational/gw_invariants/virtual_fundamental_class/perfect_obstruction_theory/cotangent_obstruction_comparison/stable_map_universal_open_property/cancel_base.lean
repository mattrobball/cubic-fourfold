module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import Mathlib.AlgebraicGeometry.Sites.Pretopology

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

/-- Precomposing an equality of the base morphism with the scheme isomorphisms `g` and `g'`
with the structure morphism `D.space.hom.hom` forces `g = g'`. The family is only assumed
étale-locally a pointed prestable family; descent uses the étale sheaf property of the
representable presheaf `yoneda.obj S`, and the local cancellation uses that a prestable family
is flat and surjective, hence an epimorphism of schemes. -/
theorem MarkedCurveFamily.cancel_toBase
    {T S : Scheme.{u}} {n : ℕ} (D : MarkedCurveFamily T n) (g g' : T ⟶ S)
    (h : D.space.hom.hom ≫ yoneda.map g = D.space.hom.hom ≫ yoneda.map g') : g = g' := by
  classical
  obtain ⟨𝒰, hloc⟩ := D.etaleLocally
  have hloc_eq : ∀ i : 𝒰.I₀, 𝒰.f i ≫ g = 𝒰.f i ≫ g' := by
    intro i
    obtain ⟨P, e, he, -⟩ := hloc i
    have hstep : ∀ k : T ⟶ S,
        e.inv ≫ pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            D.space.hom.hom ≫ yoneda.map k =
          yoneda.map P.toBase ≫ yoneda.map (𝒰.f i) ≫ yoneda.map k := by
      intro k
      have hc : pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            (D.space.hom.hom ≫ yoneda.map k) =
          pullback.snd D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            (yoneda.map (𝒰.f i) ≫ yoneda.map k) :=
        pullback.condition_assoc (f := D.space.hom.hom)
          (g := yoneda.map (𝒰.f i)) (h := yoneda.map k)
      have ha : e.inv ≫ pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            D.space.hom.hom ≫ yoneda.map k =
          e.inv ≫ pullback.snd D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            yoneda.map (𝒰.f i) ≫ yoneda.map k :=
        congrArg (fun m => e.inv ≫ m) hc
      have hb : e.inv ≫ pullback.snd D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
            yoneda.map (𝒰.f i) ≫ yoneda.map k =
          e.inv ≫ (e.hom ≫ yoneda.map P.toBase) ≫
            yoneda.map (𝒰.f i) ≫ yoneda.map k :=
        congrArg (fun m =>
          e.inv ≫ (m ≫ (yoneda.map (𝒰.f i) ≫ yoneda.map k))) he.symm
      have hcc : e.inv ≫ (e.hom ≫ yoneda.map P.toBase) ≫
            yoneda.map (𝒰.f i) ≫ yoneda.map k =
          e.inv ≫ (e.hom ≫ (yoneda.map P.toBase ≫
            (yoneda.map (𝒰.f i) ≫ yoneda.map k))) :=
        congrArg (fun m => e.inv ≫ m)
          (Category.assoc e.hom (yoneda.map P.toBase)
            (yoneda.map (𝒰.f i) ≫ yoneda.map k))
      exact ha.trans (hb.trans (hcc.trans (Iso.inv_hom_id_assoc e _)))
    have h1 : e.inv ≫ pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
          D.space.hom.hom ≫ yoneda.map g =
        e.inv ≫ pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i)) ≫
          D.space.hom.hom ≫ yoneda.map g' := by
      have h' := congrArg
        (fun k : D.space.left.obj ⟶ yoneda.obj S =>
          (e.inv ≫ pullback.fst D.space.hom.hom (yoneda.map (𝒰.f i))) ≫ k) h
      simpa only [Category.assoc] using h'
    have h3 : yoneda.map P.toBase ≫ yoneda.map (𝒰.f i) ≫ yoneda.map g =
        yoneda.map P.toBase ≫ yoneda.map (𝒰.f i) ≫ yoneda.map g' :=
      (hstep g).symm.trans (h1.trans (hstep g'))
    have hmap : yoneda.map (P.toBase ≫ 𝒰.f i ≫ g) =
        yoneda.map (P.toBase ≫ 𝒰.f i ≫ g') := by
      simpa only [Functor.map_comp] using h3
    have hcancel : P.toBase ≫ 𝒰.f i ≫ g = P.toBase ≫ 𝒰.f i ≫ g' :=
      yoneda.map_injective hmap
    have hEpi : Epi P.toBase :=
      AlgebraicGeometry.Flat.epi_of_flat_of_surjective P.toBase
    exact hEpi.left_cancellation (𝒰.f i ≫ g) (𝒰.f i ≫ g') hcancel
  have hSheaf : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.etaleTopology) (yoneda.obj S)
  have hSieve : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology T :=
    𝒰.mem_grothendieckTopology (P := @Etale)
  have hSheafSieve : Presieve.IsSheafFor (yoneda.obj S)
      (Sieve.ofArrows 𝒰.X 𝒰.f).arrows :=
    hSheaf (Sieve.ofArrows 𝒰.X 𝒰.f) hSieve
  have hSheafPresieve : Presieve.IsSheafFor (yoneda.obj S)
      (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    (Presieve.isSheafFor_iff_generate
      (P := yoneda.obj S) (Presieve.ofArrows 𝒰.X 𝒰.f)).mpr hSheafSieve
  have hSep : Presieve.IsSeparatedFor (yoneda.obj S)
      (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    hSheafPresieve.isSeparatedFor
  refine hSep.ext (t₁ := g) (t₂ := g') ?_
  intro Y f hf
  cases hf with
  | mk i =>
    simpa using hloc_eq i

end HodgeAtoms.Stack
