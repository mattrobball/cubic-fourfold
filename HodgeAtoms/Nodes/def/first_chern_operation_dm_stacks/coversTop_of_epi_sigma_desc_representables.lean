module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- A jointly epimorphic family of representable sheaves to the terminal sheaf
comes from a family covering the terminal object (`CoversTop`). -/
@[blueprint "coversTop_of_epi_sigma_desc_representables"]
theorem coversTop_of_epi_sigma_desc_representables
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {I : Type w} (Y : I → D)
    [HasCoproduct (fun i => (presheafToSheaf K (Type w)).obj (yoneda.obj (Y i)))]
    (hY : Epi (Sigma.desc (fun i =>
      IsTerminal.from terminalIsTerminal
        ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i)))))) :
    K.CoversTop Y := by
  classical
  let P : I → Dᵒᵖ ⥤ Type w := fun i => yoneda.obj (Y i)
  let Q : Dᵒᵖ ⥤ Type w := (Functor.const Dᵒᵖ).obj (PUnit.{w + 1})
  have hQ : IsTerminal Q := Functor.isTerminalConst Dᵒᵖ Types.isTerminalPUnit
  let θ : ∀ i, P i ⟶ Q := fun i => IsTerminal.from hQ (P i)
  let φ : (∐ P) ⟶ Q := Sigma.desc θ
  have hφ_loc : Presheaf.IsLocallySurjective K φ := by
    rw [← Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
    rw [Sheaf.isLocallySurjective_iff_epi]
    haveI := Adjunction.leftAdjoint_preservesColimits (sheafificationAdjunction K (Type w))
    have hFQ : IsTerminal ((presheafToSheaf K (Type w)).obj Q) :=
      IsTerminal.ofIso (Sheaf.isTerminalTerminal K Types.isTerminalPUnit)
        (sheafificationIso (Sheaf.terminal K Types.isTerminalPUnit))
    haveI := hY
    let tiso : (presheafToSheaf K (Type w)).obj Q ≅ (⊤_ (Sheaf K (Type w))) :=
      IsTerminal.uniqueUpToIso hFQ terminalIsTerminal
    have hdesc := sigmaComparison_map_desc (presheafToSheaf K (Type w)) P Q θ
    have hterm : (Sigma.desc (fun i => (presheafToSheaf K (Type w)).map (θ i))) ≫ tiso.hom =
        (Sigma.desc (fun i =>
          IsTerminal.from terminalIsTerminal
            ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i))))) :=
      terminalIsTerminal.hom_ext _ _
    have hfact : (presheafToSheaf K (Type w)).map φ ≫ tiso.hom =
        inv (sigmaComparison (presheafToSheaf K (Type w)) P) ≫
          (Sigma.desc (fun i =>
            IsTerminal.from terminalIsTerminal
              ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i))))) := by
      rw [← hterm, ← hdesc, Category.assoc, ← Category.assoc,
        IsIso.inv_hom_id, Category.id_comp]
    have hepi1 : Epi (inv (sigmaComparison (presheafToSheaf K (Type w)) P) ≫
        (Sigma.desc (fun i =>
          IsTerminal.from terminalIsTerminal
            ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i)))))) := inferInstance
    have hepi2 : Epi ((presheafToSheaf K (Type w)).map φ ≫ tiso.hom) := hfact ▸ hepi1
    exact (epi_comp_iff_of_isIso _ _).mp hepi2
  intro X
  have hmem : Presheaf.imageSieve φ PUnit.unit ∈ K X :=
    Presheaf.imageSieve_mem K φ PUnit.unit
  have heq : Presheaf.imageSieve φ PUnit.unit = Sieve.ofObjects Y X := by
    ext V f
    constructor
    · rintro ⟨t, -⟩
      obtain ⟨⟨j⟩, y, -⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj (op V)) (coproductIsCoproduct P)) t
      exact ⟨j, ⟨y⟩⟩
    · rintro ⟨i, ⟨a⟩⟩
      have hsub : Subsingleton (Q.obj (op V)) :=
        inferInstanceAs (Subsingleton PUnit.{w + 1})
      exact ⟨(Sigma.ι P i).app (op V) a, @Subsingleton.elim _ hsub _ _⟩
  rwa [heq] at hmem

end HodgeAtoms.Stack
